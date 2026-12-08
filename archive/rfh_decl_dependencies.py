import array, collections, json, pathlib, sys, struct, os
out=pathlib.Path("evidence"); out.mkdir(exist_ok=True)
# Compact graph: each expression has at most three expression children and one name reference.
# Index zero is a valid expression, so store child indices plus one.
A=array.array("I"); B=array.array("I"); C=array.array("I"); N=array.array("I")
names={0:""}; declarations={}; groups=[]
def put_expr(i, a=None,b=None,c=None,n=0):
    assert i==len(A), ("nonsequential expression ID",i,len(A))
    for j in (a,b,c):
        assert j is None or 0<=j<i, ("invalid expression child",i,j)
    A.append(0 if a is None else a+1); B.append(0 if b is None else b+1); C.append(0 if c is None else c+1); N.append(n)
def declare(d,k,group=-1):
    n=d["name"]
    assert n not in declarations, ("duplicate declaration",n)
    roots=[d["type"]]
    if "value" in d: roots.append(d["value"])
    for r in d.get("rules",[]): roots.append(r["rhs"])
    extra=[r["ctor"] for r in d.get("rules",[])]
    if "induct" in d: extra.append(d["induct"])
    declarations[n]={"kind":k,"roots":roots,"extra":extra,"group":group}
counts=collections.Counter()
with open("solution.ndjson") as f:
    for i,line in enumerate(f,1):
        obj=json.loads(line)
        if "ie" in obj:
            j=obj["ie"]
            k=next(k for k in obj if k!="ie"); d=obj[k]
            counts["expr:"+k]+=1
            if k=="app": put_expr(j,d["fn"],d["arg"])
            elif k in ("lam","forallE"): put_expr(j,d["type"],d["body"])
            elif k=="letE": put_expr(j,d["type"],d["value"],d["body"])
            elif k=="proj": put_expr(j,d["struct"],n=d["typeName"])
            elif k=="const": put_expr(j,n=d["name"])
            elif k in ("sort","bvar","natVal","strVal"): put_expr(j)
            else: raise ValueError(("unrecognized expr",i,k))
        elif "in" in obj:
            j=obj["in"]; d=obj.get("str",obj.get("num")); assert j not in names
            pre=names[d["pre"]]; part=str(d.get("str",d.get("i")))
            names[j]=(pre+"." if pre else "")+part
        elif "il" in obj or "meta" in obj: pass
        elif "inductive" in obj:
            d=obj["inductive"]; g=len(groups); members=[]
            for key,kind in [("types","inductive"),("ctors","constructor"),("recs","recursor")]:
                for decl in d[key]:
                    declare(decl,kind,g); members.append(decl["name"])
            groups.append(members)
        else:
            assert len(obj)==1,obj
            k,d=next(iter(obj.items()))
            assert k in ("def","thm","opaque","axiom","quot"),k
            declare(d,k)
        if i%10000000==0: print("PARSED",i,flush=True)
print("PARSE COMPLETE",len(A),len(names),len(declarations),flush=True)
# Save exact direct syntactic adjacency, with inductive block closure separately specified.
# A compiled traversal avoids Python overhead; generation stamps avoid clearing a 400MB table per declaration.
with open("graph.bin","wb") as f:
    f.write(struct.pack("<Q",len(A)))
    for a in (A,B,C,N): a.tofile(f)
with open("decls.tsv","w") as f:
    for n,d in declarations.items():
        f.write(str(n)+"\t"+",".join(str(x) for x in d["roots"])+"\n")
del A,B,C,N
# C++ emits edges for each declaration, including type and value dependencies.
import subprocess
subprocess.run(["g++","-O3","-std=c++17","archive/rfh_decl_edges.cpp","-o","/tmp/rfh_decl_edges"],check=True)
subprocess.run(["/tmp/rfh_decl_edges","graph.bin","decls.tsv","edges.tsv"],check=True)
edges={}
with open("edges.tsv") as f:
    for line in f:
        n,refs=line.rstrip("\n").split("\t")
        edges[int(n)]=set(map(int,refs.split(","))) if refs else set()
assert set(edges)==set(declarations)
def closure(root,blocks):
    seen=set(); todo=[root]
    while todo:
        n=todo.pop()
        if n in seen: continue
        assert n in declarations, ("unresolved constant",n,names.get(n))
        seen.add(n); d=declarations[n]
        todo.extend(edges[n]); todo.extend(d["extra"])
        if blocks and d["group"]>=0: todo.extend(groups[d["group"]])
    return seen
targets={name:n for n,name in names.items() if name in ("RFH123S.rh_rfh123s","rh4_exact_mathlib")}
assert set(targets)=={"RFH123S.rh_rfh123s","rh4_exact_mathlib"},targets
# Name prefixes are NOT module provenance. Supply them as a provisional mechanical view only.
def family(name):
    for p in ("RFH123S","OAI","Lib","New"):
        if name.startswith(p+".") or name.startswith("_private."+p+"."): return p
    return "unclassified"
summary={"export_expression_counts":dict(counts),"all_declarations":len(declarations),"targets":{}}
for target,n in targets.items():
    record={}
    for mode in ("syntactic","inductive_block"):
        ids=closure(n,mode=="inductive_block")
        rows=[{"name":names[x],"id":x,"kind":declarations[x]["kind"],"prefix_class":family(names[x]),"direct_refs":[names[y] for y in sorted(edges[x])],"metadata_refs":[names[y] for y in declarations[x]["extra"]],"inductive_group":declarations[x]["group"]} for x in sorted(ids)]
        tag=target.replace(".","_")+"-"+mode
        with open(out/(tag+".jsonl"),"w") as f:
            for row in rows: f.write(json.dumps(row,ensure_ascii=False)+"\n")
        bykind=collections.Counter(r["kind"] for r in rows)
        byfamily=collections.Counter(r["prefix_class"] for r in rows)
        bypair=collections.Counter(r["prefix_class"]+":"+r["kind"] for r in rows)
        record[mode]={"total_including_root":len(ids),"direct_refs":len(edges[n]),"kind":dict(bykind),"prefix_only_not_provenance":dict(byfamily),"prefix_kind":dict(bypair)}
    summary["targets"][target]=record
(out/"dependency-summary.json").write_text(json.dumps(summary,indent=2))
print(json.dumps(summary,indent=2),flush=True)
