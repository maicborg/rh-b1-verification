import hashlib, json, os, pathlib, shutil, time, urllib.request, urllib.parse, zipfile
from rfh_archive_to_aruba import get_token, OPENER, ENDPOINT
ROWS = [["16103689782",1034522129,"1a9233e38e2b9442593064300d20021d1ca2aa7a84dd8f016139a41dc7266d51"],["16083385285",419430528,"553abd1033553fc149e5853e245453feca23a1d1db957814fe19cad35ff36446"],["16081163783",368395344,"22275fd438fc28920f5d980b2e12a89da53d7240db788295a0ec9f7503dd3c2a"],["16081828045",1671234,"bbdfc572e0bb30bf8010ff4a877b9b1cc253a0edd39bcd43349536452db0b3dd"]]
root=pathlib.Path("restore")
root.mkdir(exist_ok=True)
evidence=pathlib.Path("evidence")
evidence.mkdir(exist_ok=True)
def recover(id,size,sha):
    p=root/(id+".zip")
    url=ENDPOINT+"?"+urllib.parse.urlencode({"op":"restore-read","id":id})
    with p.open("wb") as out:
        for start in range(0,size,32*1024*1024):
            end=min(size-1,start+32*1024*1024-1)
            for attempt in range(5):
                try:
                    req=urllib.request.Request(url,headers={"X-RFH-OIDC":get_token(attempt>0),"Range":f"bytes={start}-{end}","Accept-Encoding":"identity"})
                    with OPENER.open(req,timeout=180) as resp:
                        assert resp.status==206 and resp.headers.get("Content-Range")==f"bytes {start}-{end}/{size}"
                        data=resp.read(end-start+2)
                    assert len(data)==end-start+1
                    break
                except Exception:
                    if attempt==4: raise
                    time.sleep(2**attempt)
            out.write(data)
    with p.open("rb") as f: actual=hashlib.file_digest(f,"sha256").hexdigest()
    assert p.stat().st_size==size and actual==sha,id
    print("ARUBA RESTORE VERIFIED",id,size,actual,flush=True)
    with (evidence/"restore-sha256.log").open("a") as f: f.write(f"{id} {size} {actual}\n")
    dest=root/id
    dest.mkdir(exist_ok=True)
    with zipfile.ZipFile(p) as z:
        assert z.testzip() is None
        for n in z.namelist():
            q=pathlib.PurePosixPath(n)
            assert not q.is_absolute() and ".." not in q.parts
        z.extractall(dest)
    p.unlink()
for row in ROWS: recover(*row)
