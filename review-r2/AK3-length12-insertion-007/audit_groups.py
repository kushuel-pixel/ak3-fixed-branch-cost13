from pathlib import Path
p=Path(__file__).resolve().parent
g=p/'generate_packs.py'
s=g.read_text(encoding='utf-8-sig')
s=s.replace("    (p/(new+'.lean')).write_text(s,encoding='utf8')","    gi=int(new[-2:])\n    s=s.replace('end AK3.Cost13.Batch',f'#print axioms groupClose{gi}\nend AK3.Cost13.Batch')\n    (p/(new+'.lean')).write_text(s,encoding='utf8')")
g.write_text(s,encoding='utf8')
for x in sorted(p.glob('AK3Cap13PackGroup*.lean')):
    s=x.read_text(encoding='utf-8-sig'); i=int(x.stem[-2:])
    s=s.replace('end AK3.Cost13.Batch',f'#print axioms groupClose{i}\nend AK3.Cost13.Batch')
    x.write_text(s,encoding='utf8')

