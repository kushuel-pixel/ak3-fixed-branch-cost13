from pathlib import Path
import json,re
p=Path(__file__).resolve().parent
m=json.loads((p/'manifest.json').read_text(encoding='utf-8-sig'))
reuse={0,1,2,684}
rows=[x for x in m['shards'] if x['id'] not in reuse]
mp={x['name']:x['name'] for x in m['shards'] if x['id'] in reuse}
out=[]
for k in range(0,len(rows),4):
    it=rows[k:k+4]
    nn='AK3Cap13Pack%03d'%(k//4)
    parts=[]
    for x in it:
        name=x['name']
        s=(p/(name+'.lean')).read_text(encoding='utf-8-sig')
        parts.append(s if len(parts)==0 else re.sub(r'^(import [^\n]*\n)+\n','',s,count=1))
        mp[name]=nn
    (p/(nn+'.lean')).write_text('\n'.join(parts),encoding='utf8')
    out.append(dict(name=nn,ids=[x['id'] for x in it],words=sum(x['words'] for x in it)))
groupmap={n:n.replace('Group','PackGroup') for n in m['groups']}
for name,new in groupmap.items():
    s=(p/(name+'.lean')).read_text(encoding='utf-8-sig')
    imports=list(dict.fromkeys(mp[x] for x in re.findall(r'^import (\w+)$',s,re.M)))
    s=re.sub(r'^(import [^\n]*\n)+',''.join('import '+x+'\n' for x in imports),s,count=1)
    gi=int(new[-2:])
    s=s.replace('end AK3.Cost13.Batch',f'#print axioms groupClose{gi}\nend AK3.Cost13.Batch')
    (p/(new+'.lean')).write_text(s,encoding='utf8')
s=(p/'AK3Cap13BatchDone.lean').read_text(encoding='utf-8-sig')
for name,new in groupmap.items():s=s.replace('import '+name,'import '+new)
s=s.replace('simp only [allBuckets,List.mem_append]','simp only [allBuckets,List.mem_append,or_assoc]')
s='import AK3Cap13CoverChecked\n'+s.replace('theorem bucketCover : leaves [] 6 = allBuckets := by decide +kernel','theorem bucketCover : leaves [] 6 = allBuckets := AK3.Cost13.CoverOnly.coverChecked')
(p/'AK3Cap13PackDone.lean').write_text(s,encoding='utf8')
(p/'packs.json').write_text(json.dumps(dict(packs=out,groups=list(groupmap.values()),reuse=sorted(reuse)),indent=2),encoding='utf8')
print(len(out),'packs',sum(len(x['ids']) for x in out),'shards')

