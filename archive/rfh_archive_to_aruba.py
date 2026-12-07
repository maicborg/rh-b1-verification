import os, json, hashlib, subprocess, time, urllib.request, urllib.parse, urllib.error, zipfile, shutil, html, pathlib, posixpath
from pathlib import Path
C=[{"id":"15695507063","name":"rfh123s-build-logs","size":27111,"sha256":"8461544ec58dd7a83f990bc4632317a23c219c67c8d7cf70698f55286e7b978b","run":47057820109,"section":"08"},{"id":"15695742837","name":"micro-PoleAlgebra","size":498,"sha256":"945a3ff6db0c95bea1feb837406e1176191c23666a562efe016d6fe633f1c97d","run":47057820109,"section":"08"},{"id":"15696016140","name":"perron-literature-audit","size":1407,"sha256":"6602a697419536fd6f091c1e4559cd17d03ee1e94c1cafe7b0c26d5eff391c84","run":47057820109,"section":"08"},{"id":"15696308777","name":"qrh-port-v68","size":7968936,"sha256":"b4afddf67958ce26bfcc012d3b51779e3de3bb3d63697e66a66611a72f54f991","run":47057819950,"section":"08"},{"id":"15696400131","name":"micro-TentKernel","size":280,"sha256":"e27cb4fa3951716382015bde9f79136d3e94eae10b720aa8c82a75f88a365c19","run":47057820109,"section":"08"},{"id":"15774594321","name":"rh2-independent-source-1","size":9010703,"sha256":"29769ecc27bad14f3cf9a5938eca75c12d78d6195b51012da44595528117281c","run":47210556903,"section":"08"},{"id":"16005242431","name":"rh4-independent-compact-47692442389-1","size":1675298,"sha256":"9d8517decb624ec7a9b09a642da361a31576be866624a6633b0c812197bcc608","run":47692442389,"section":"08"},{"id":"16005248552","name":"rh4-independent-wiener-47691689663-1","size":427435,"sha256":"19a8612920c7c6528dbf7a9067d3900daa3270a214fed52a05e5f3de81811a5b","run":47691689663,"section":"08"},{"id":"16007130269","name":"rh4-independent-row-47692442389-1","size":183300982,"sha256":"b2908756d8b48dd5ff6ff61c4ea69c3c430d32f8a0b987db8769092982f01ab6","run":47692442389,"section":"08"},{"id":"16012087228","name":"rh4-independent-compact-47692532858-1","size":1138436339,"sha256":"9724d37b7981417fd630dca64cfff695527655b7762cc4f059ba7f6c43cfe753","run":47692532858,"section":"08"},{"id":"16016186203","name":"rh4-independent-final-47709267795-1","size":30773168,"sha256":"3bfbc1d4397ee685113954030ccb2837b961c83a8e3ca607cbc6d9ed9b200fc6","run":47709267795,"section":"08"},{"id":"16040294402","name":"rh4-independent-qrh-47769646488-1","size":2061658214,"sha256":"7a8c33dfba94f67bbe787536f1da2647433308cfb6f1a9a14e03565c470df4a1","run":47769646488,"section":"08"},{"id":"16042510922","name":"rh4-independent-final-47769646488-1","size":67677977,"sha256":"18c7786f65f5463de096d83eaddec50e02a0bcc47dcff3ff97aac5fb10a70d43","run":47769646488,"section":"08"},{"id":"16080539613","name":"rfh-pins-lake-part-00","size":64532730,"sha256":"40251bb80fc1311a544a2e2a106974fb957a9eda3c4777cec2713eb40e6f7360","run":47870486986,"section":"06"},{"id":"16081108630","name":"rfh-pins-evidence-manifest","size":3922,"sha256":"638a15966939a648272f93e44bdfd589976cfff098248af52e10b4a8045d07a9","run":47870486986,"section":"08"},{"id":"16081163783","name":"rfh-pins-lean-part-01","size":368395344,"sha256":"22275fd438fc28920f5d980b2e12a89da53d7240db788295a0ec9f7503dd3c2a","run":47870486986,"section":"07"},{"id":"16081554109","name":"rfh-pins-upstream-part-02","size":419430528,"sha256":"2344f48700116c6498478292dddb1d3ea8918bc809a6b29426ecc569fde08f8f","run":47870486986,"section":"04"},{"id":"16081733720","name":"rfh-pins-upstream-part-01","size":419430528,"sha256":"57c62e9143056653d3d49c30c6ab90b77559993ad65c02e84079b2dcd665b6b6","run":47870486986,"section":"04"},{"id":"16081828045","name":"rfh-pins-lean-manifest","size":1671234,"sha256":"bbdfc572e0bb30bf8010ff4a877b9b1cc253a0edd39bcd43349536452db0b3dd","run":47870486986,"section":"07"},{"id":"16081968413","name":"rfh-pins-upstream-part-03","size":419430528,"sha256":"9de350de7d472b253a7ff4fbcbfa6566e6d26110f0325d58b9991387f7f3304b","run":47870486986,"section":"04"},{"id":"16082057468","name":"rfh-pins-rfh-manifest","size":32555,"sha256":"efc766307aa85a56856a1462894034d89a69741e6c539a1cad11f1a006426459","run":47870486986,"section":"03"},{"id":"16082062482","name":"rfh-pins-evidence-part-00","size":58695233,"sha256":"29a4b14a10c361e339814ac714a73500c3336fe3eda20fa6a70442a0a9ac61c6","run":47870486986,"section":"08"},{"id":"16082573361","name":"rfh-pins-upstream-part-00","size":419430528,"sha256":"2b143a0ec5e2741f1ecf137bf126bb7ad9266d2c8a5851b68104ba6a2a71ddee","run":47870486986,"section":"04"},{"id":"16082606539","name":"rfh-pins-lake-manifest","size":1477019,"sha256":"71d729cc3c8b5bc9ef30388978b8bac285a10719b8173f30651a8429fa8ed2b1","run":47870486986,"section":"06"},{"id":"16082616310","name":"rfh-pins-rfh-part-00","size":970076,"sha256":"120330c8bf662a18df4027b813382bb9c513c95edf88e216daf98fc6bfa8da6a","run":47870486986,"section":"03"},{"id":"16082621853","name":"rfh-pins-upstream-manifest","size":27655322,"sha256":"e950610482b1a716f9175251768ad4f65cd2798b0eb0d69223a57c294ee12376","run":47870486986,"section":"04"},{"id":"16083371044","name":"rfh-pins-upstream-part-04","size":177282587,"sha256":"4948fe097e0d2246c4c81930d31efa6eb1bc2fd46bfc08cd9000d9442d3d0024","run":47870486986,"section":"04"},{"id":"16083385285","name":"rfh-pins-lean-part-00","size":419430528,"sha256":"553abd1033553fc149e5853e245453feca23a1d1db957814fe19cad35ff36446","run":47870486986,"section":"07"}]
REPO="maicborg/rh-b1-verification"
ENDPOINT="https://www.maicolborghetti.com/rh/rfh-permanente.php"
AUD="rfh-aruba-20261207"
CHUNK=4194304
ROOT=Path("work"); ROOT.mkdir(exist_ok=True)
TOKEN=""; TOKEN_AT=0
def digest(p):
    with open(p,"rb") as f: return hashlib.file_digest(f,"sha256").hexdigest()
def get_token(force=False):
    global TOKEN,TOKEN_AT
    if force or not TOKEN or time.monotonic()-TOKEN_AT>180:
        u=os.environ["ACTIONS_ID_TOKEN_REQUEST_URL"]
        u+=("&" if "?" in u else "?")+urllib.parse.urlencode({"audience":AUD})
        req=urllib.request.Request(u,headers={"Authorization":"Bearer "+os.environ["ACTIONS_ID_TOKEN_REQUEST_TOKEN"]})
        with urllib.request.urlopen(req,timeout=30) as f: TOKEN=json.load(f)["value"]
        TOKEN_AT=time.monotonic()
    return TOKEN
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,*args,**kwargs): return None
OPENER=urllib.request.build_opener(NoRedirect())
def api(op,method="GET",params=None,data=None):
    q={"op":op};q.update(params or {})
    url=ENDPOINT+"?"+urllib.parse.urlencode(q)
    for i in range(5):
        h={"X-RFH-OIDC":get_token()}
        if data is not None:
            h.update({"Content-Type":"application/octet-stream","X-RFH-Chunk-SHA256":hashlib.sha256(data).hexdigest()})
        try:
            req=urllib.request.Request(url,data=data,headers=h,method=method)
            with OPENER.open(req,timeout=180) as f: return json.load(f)
        except urllib.error.HTTPError as e:
            body=e.read(16384).decode("utf-8","replace")
            if e.code==401 and i==0: get_token(True);continue
            if e.code==409: return {"conflict":True}
            if e.code not in (429,500,502,503,504) or i==4: raise RuntimeError(f"Aruba HTTP {e.code}: {body[:500]}")
        except (OSError,ValueError) as e:
            if i==4: raise RuntimeError(f"Aruba transfer error: {type(e).__name__}")
        time.sleep(2**i)
    raise RuntimeError("API retry exhausted")
def download(row):
    p=ROOT/(row["id"]+".zip")
    if not p.exists() or p.stat().st_size!=row["size"] or digest(p)!=row["sha256"]:
        subprocess.run(["curl","-fLsS","--retry","3","-H","Authorization: Bearer "+os.environ["GH_TOKEN"],f"https://api.github.com/repos/{REPO}/actions/artifacts/{row['id']}/zip","-o",str(p)],check=True)
    assert p.stat().st_size==row["size"] and digest(p)==row["sha256"],row["id"]
    return p
def upload(row,p):
    assert p.stat().st_size==row["size"] and digest(p)==row["sha256"]
    s=api("import-status",params={"id":row["id"]})
    if s.get("complete"):
        assert s["sha256"]==row["sha256"];print(row["id"],"already verified");return
    offset=int(s["offset"])
    with p.open("rb") as f:
        while offset<row["size"]:
            f.seek(offset);data=f.read(min(CHUNK,row["size"]-offset))
            s=api("import-chunk","PUT",{"id":row["id"],"offset":offset},data)
            if s.get("conflict"): s=api("import-status",params={"id":row["id"]})
            assert s.get("ok"),s
            new=int(s["offset"]);assert offset<=new<=row["size"]
            if new==offset: raise RuntimeError("Offset non avanzato")
            offset=new
            if offset==row["size"] or offset%(128*1024*1024)==0: print(row["id"],offset,"/",row["size"],flush=True)
    s=api("import-status",params={"id":row["id"]})
    assert s.get("complete") and s["sha256"]==row["sha256"],s
    print("VERIFIED",row["id"],row["sha256"],flush=True)
def build_html():
    source=next(x for x in C if x["id"]=="15774594321")
    p=download(source)
    raw=ROOT/"raw";raw.mkdir(exist_ok=True)
    with zipfile.ZipFile(p) as z:
        for i in z.infolist():
            q=pathlib.PurePosixPath(i.filename)
            assert not q.is_absolute() and ".." not in q.parts
        z.extractall(raw)
    subprocess.run(["sha256sum","-c","SHA256SUMS"],cwd=raw,check=True)
    A=ROOT/"RFH_123_semplificata_V1";A.mkdir(exist_ok=True)
    S=A/"sources";S.mkdir(exist_ok=True)
    names=subprocess.check_output(["tar","--zstd","-tf",str((raw/"source.tar.zst").resolve())],text=True).splitlines()
    for n in names:
        q=pathlib.PurePosixPath(n);assert not q.is_absolute() and ".." not in q.parts
    subprocess.run(["tar","--zstd","-xf",str((raw/"source.tar.zst").resolve()),"-C",str(S)],check=True)
    shutil.copyfile(raw/"sources.sha256",S/"sources.sha256")
    subprocess.run(["sha256sum","-c","sources.sha256"],cwd=S,check=True,stdout=subprocess.DEVNULL)
    lean=sorted(S.rglob("*.lean"));assert len(lean)==3789,len(lean)
    for name in ["lake-manifest.json","lean-toolchain","graph.json","producer.json","prepare.log","SHA256SUMS"]:
        if (raw/name).exists():
            q=A/"10_Riproducibilita_e_checksum"/"provenienza"/name;q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(raw/name,q)
    Cdir=A/"10_Riproducibilita_e_checksum";Cdir.mkdir(exist_ok=True)
    (Cdir/"catalogo.json").write_text(json.dumps(C,indent=2,ensure_ascii=False),encoding="utf-8")
    folders=["00_Introduzione_e_cronologia","01_Paper","02_Dimostrazione_matematica","03_Sorgenti_Borghetti","04_Sorgenti_OpenAI","05_Sorgenti_Alpoge","06_Mathlib_e_dipendenze","07_Lean_e_kernel","08_Audit_e_compilazioni","09_Bibliografia","10_Riproducibilita_e_checksum","11_Storia_del_laboratorio"]
    labels=["Introduzione e cronologia","Paper Riemann for Humans","Dimostrazione matematica","Sorgenti Borghetti","Sorgenti OpenAI","Sorgenti Alpöge–Claude","Mathlib e dipendenze","Lean e kernel indipendenti","Audit e compilazioni","Bibliografia e pin","Riproducibilità e checksum","Storia del laboratorio"]
    E=html.escape
    CSS="*{box-sizing:border-box}body{margin:0;background:#f4f3ef;color:#202b36;font:16px/1.6 system-ui,sans-serif}header{background:#152231;color:white;padding:25px;border-bottom:4px solid #ae925d}main{max-width:1180px;margin:auto;padding:28px}h1{font-size:clamp(28px,5vw,45px);line-height:1.13}section,.tile{background:white;border:1px solid #deded6;padding:20px;margin:12px 0;border-radius:6px}a{color:#175681;overflow-wrap:anywhere}table{width:100%;border-collapse:collapse;font-size:14px}td,th{padding:9px;border-bottom:1px solid #ddd;text-align:left;overflow-wrap:anywhere}pre{white-space:pre-wrap;overflow-wrap:anywhere;background:#e8edf0;padding:16px;font:13px/1.5 monospace}.grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(230px,1fr));gap:10px}.tile{display:block;color:#202b36;text-decoration:none}.pending{color:#875319}.small{font-size:13px}footer{margin-top:32px;color:#586673} @media print{header,nav,footer{display:none}main{padding:0}section{border:0}}"
    def rel(p,q): return urllib.parse.quote(os.path.relpath(q,p.parent).replace(os.sep,"/"),safe="/.-_")
    def link(p,q,label):return '<a href="'+rel(p,q)+'">'+E(label)+'</a>'
    def write(p,title,body):
        p.parent.mkdir(parents=True,exist_ok=True)
        p.write_text('<!doctype html><html lang="it"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>'+E(title)+' | RFH</title><style>'+CSS+'</style></head><body><header><strong>RIEMANN FOR HUMANS</strong><br>Maicol Borghetti · archivio scientifico 07.12.2026</header><main><nav>'+link(p,A/"index.html","Indice generale")+'</nav><h1>'+E(title)+'</h1>'+body+'<footer>Candidato congelato ef0fd8c1632206856f8fa4efefb3e84405e98eed. Edizione di conservazione, non prova scientificamente certificata.</footer></main></body></html>',encoding="utf-8")
    def table(headers,rows):
        return "<table><thead><tr>"+"".join("<th>"+E(x)+"</th>" for x in headers)+"</tr></thead><tbody>"+"".join("<tr>"+"".join("<td>"+str(x)+"</td>" for x in row)+"</tr>" for row in rows)+"</tbody></table>"
    views=A/"sorgenti-html"
    for f in lean:
        q=f.relative_to(S);p=views/q.with_suffix(".html")
        write(p,str(q),"<p>"+link(p,f,"File Lean originale")+" · SHA-256 <code>"+digest(f)+"</code></p><pre>"+E(f.read_text(encoding="utf-8"))+"</pre>")
    for i,groups in [(3,["RFH123S"]),(4,["OAI"]),(5,["Lib","New","Statements.lean"]),(6,["PrimeNumberTheoremAnd","RellichKondrachov"])]:
        p=A/folders[i]/"index.html"
        fs=[f for f in lean if f.relative_to(S).parts[0] in groups]
        write(p,labels[i],"<p>"+str(len(fs))+" moduli originali del montaggio.</p>"+table(["Modulo","HTML","Lean"],[(E(str(f.relative_to(S))),link(p,views/f.relative_to(S).with_suffix(".html"),"Leggi"),link(p,f,"Originale")) for f in fs]))
    def objects(p,ids):
        return table(["Pacchetto","Byte","SHA-256","File locale"],[(E(r["name"])+"<br>ID "+r["id"],r["size"],"<code>"+r["sha256"]+"</code>",link(p,A/"objects"/(r["id"]+".zip"),"ZIP originale")) for r in C if ids(r)])
    p=A/folders[0]/"index.html"
    write(p,labels[0],"<section><p>Programma RFH: spiegare l’ipotesi di Riemann con una catena matematica comprensibile e controllabile.</p><p>3 dicembre: congelamento candidato. 6–7 dicembre: ricompilazioni indipendenti, montaggio, provenienza di 3.789 sorgenti e replay di 99 patch. 7 dicembre: conservazione fisica e snapshot ai pin.</p></section>")
    p=A/folders[1]/"index.html"
    write(p,labels[1],"<section class=\"pending\">Bozza divulgativa; non paper definitivo e non prova autonoma.</section><h2>Una pagina: il meccanismo</h2><p>UNO: partire dall’ingresso analitico 7/8 importato. DUE: ottenere l’errore uniforme sui primi e costruire i produttori delle finestre aritmetiche e della coda. TRE: combinare dati, costo e coda nel criterio terminale, quindi usare la simmetria per la conclusione.</p><p>Il dettaglio delle disuguaglianze e delle dipendenze, le attribuzioni Borghetti/OpenAI/Alpöge e la revisione matematica restano da completare.</p><p>"+link(p,A/folders[2]/"index.html","Mappa dei sorgenti effettivi")+"</p>")
    p=A/folders[2]/"index.html"
    mods=["QRHPortAudit","PrimeErrorAssembly","UniformErrorSeal","PrimeErrorSeal","AnalyticFrontier","ReducedFinal","Final","FinalFromQRH"]
    body="<section>Catena di moduli da verificare su carta. La mappa dei file non sostituisce la chiusura logica del kernel.</section><ol>"
    for m in mods:
        f=views/"RFH123S"/(m+".html")
        if f.exists():body+="<li>"+link(p,f,m)+"</li>"
    body+="</ol><h2>Teorema finale effettivo</h2><pre>"+E((S/"RFH123S/FinalFromQRH.lean").read_text())+"</pre>"
    write(p,labels[2],body)
    p=A/folders[7]/"index.html"
    write(p,labels[7],"<section>Lean 4.35.0 al pin congelato; distribuzione recuperata. Audit kernel alternativo non eseguito. Non si presume identità byte-per-byte con tutti i binari originali senza prova.</section>"+objects(p,lambda r:r["section"]=="07"))
    p=A/folders[8]/"index.html"
    write(p,labels[8],"<section><h2>Audit 1</h2><p>Ricompilazione indipendente superata; audit B/C/D non integralmente chiuso.</p><h2>Audit 2</h2><p class=\"pending\">Kernel alternativi da eseguire.</p><h2>Audit 3</h2><p class=\"pending\">Revisione esterna da eseguire.</p></section>"+objects(p,lambda r:r["section"]=="08"))
    p=A/folders[9]/"index.html"
    write(p,labels[9],"<p>Pin e metadati autentici sono nei pacchetti dei repository. Bibliografia scientifica, licenze e preprint originali da completare prima della pubblicazione.</p>"+objects(p,lambda r:r["section"] in ("03","04","06","07")))
    p=A/folders[10]/"index.html"
    write(p,labels[10],"<p>Conservare il catalogo e i file in objects/. I collegamenti interni funzionano quando gli oggetti sono presenti. Il verificatore controlla dimensione e hash di tutti i pacchetti. Non è stato eseguito un test di ricompilazione offline.</p><p>"+link(p,Cdir/"catalogo.json","Catalogo JSON")+" · "+link(p,Cdir/"verifica.py","Verificatore Python")+"</p>"+objects(p,lambda r:True))
    p=A/folders[11]/"index.html"
    write(p,labels[11],"<section>La storia completa del laboratorio sarà conservata separatamente con identificativi, date, testo integrale e allegati. Questa edizione non contiene ancora quel dump. Non confondere l’archivio RFH con il backup storico del laboratorio.</section>")
    p=A/"index.html"
    write(p,"RFH 123 semplificata V1","<section><h2>Edizione di conservazione</h2><p>3.789 sorgenti Lean, 28 oggetti originali e snapshot ai pin. Stato dei file sul server separato dall’archivio offline. Candidato, non certificazione definitiva.</p></section><div class=\"grid\">"+"".join('<a class="tile" href="'+rel(p,A/f/"index.html")+'"><small>'+str(i).zfill(2)+'</small><h3>'+E(l)+'</h3></a>' for i,(f,l) in enumerate(zip(folders,labels)))+"</div>")
    (Cdir/"verifica.py").write_text("""from pathlib import Path
import json, hashlib, sys
root=Path(__file__).resolve().parent.parent
rows=json.loads((root/'10_Riproducibilita_e_checksum/catalogo.json').read_text())
bad=0
for r in rows:
 p=root/'objects'/(r['id']+'.zip')
 if not p.is_file(): print('MISSING',r['id']);bad+=1;continue
 with p.open('rb') as f: sha=hashlib.file_digest(f,'sha256').hexdigest()
 ok=p.stat().st_size==r['size'] and sha==r['sha256']
 print('PASS' if ok else 'FAIL',r['id']);bad+=not ok
print(len(rows)-bad,'/',len(rows),'verified')
sys.exit(bool(bad))
""",encoding="utf-8")
    (Cdir/"RIPRISTINO.txt").write_text("Estrarre questo ZIP in una cartella. Inserire i 28 ZIP originali in RFH_123_semplificata_V1/objects/ con i nomi <ID>.zip. Aprire index.html. Eseguire python3 10_Riproducibilita_e_checksum/verifica.py. I gruppi rfh-pins-* si ricompongono estraendo i part-* e concatenandoli nell'ordine numerico; verificare SHA256SUMS e ORIGINAL-SHA256 dei manifest prima dell'estrazione del tar.zst. I checkpoint e le cache originarie non recuperate non devono essere ricostruiti e spacciati per originali. La prova di build offline resta un test separato.\n",encoding="utf-8")
    out=ROOT/"html.zip"
    with zipfile.ZipFile(out,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
        for f in sorted(A.rglob("*")):
            if f.is_file():
                q=f.relative_to(ROOT).as_posix()
                info=zipfile.ZipInfo(q,(2026,12,7,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16
                z.writestr(info,f.read_bytes(),compress_type=zipfile.ZIP_DEFLATED,compresslevel=6)
    with zipfile.ZipFile(out) as z:assert z.testzip() is None
    row={"id":"html","name":"Indice HTML autonomo","size":out.stat().st_size,"sha256":digest(out),"section":"00"}
    assert row["size"]<=157286400
    s=api("register-html","POST",{"size":row["size"],"sha256":row["sha256"]},b"")
    assert s.get("ok") and s["sha256"]==row["sha256"]
    upload(row,out)
def main():
    s=api("import-probe")
    assert s.get("ok") and s["php_int_size"]==8 and s["zip_archive"] and s["chunk"]==CHUNK,s
    print("Server probe:",s,flush=True)
    group=os.environ["GROUP"]
    if group=="html":build_html();return
    def which(r):
        if r["id"]=="16040294402":return "qrh"
        if r["id"]=="16012087228":return "compact"
        if r["name"].startswith("rfh-pins-upstream"):return "upstream"
        if r["name"].startswith("rfh-pins-lean"):return "lean"
        if r["name"].startswith("rfh-pins-"):return "pins"
        return "audit"
    for r in C:
        if which(r)!=group:continue
        p=download(r);upload(r,p);p.unlink()
if __name__=="__main__":main()
