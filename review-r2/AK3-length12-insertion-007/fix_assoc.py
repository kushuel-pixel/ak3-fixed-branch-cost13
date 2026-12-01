from pathlib import Path
p=Path(__file__).resolve().parent
for name in ('gen_cover.py','AK3Cap13CoverChecked.lean'):
    path=p/name
    s=path.read_text(encoding='utf-8-sig').replace('List.append_nil,','List.append_nil,List.append_assoc,')
    path.write_text(s,encoding='utf8')
for name in ('generate_packs.py','AK3Cap13PackDone.lean'):
    path=p/name
    s=path.read_text(encoding='utf-8-sig')
    if name.endswith('.py'):
        key="(p/'AK3Cap13PackDone.lean').write_text(s,encoding='utf8')"
        s=s.replace(key,"s=s.replace('simp only [allBuckets,List.mem_append]','simp only [allBuckets,List.mem_append,or_assoc]')\ns='import AK3Cap13CoverChecked\\n'+s.replace('theorem bucketCover : leaves [] 6 = allBuckets := by decide +kernel','theorem bucketCover : leaves [] 6 = allBuckets := AK3.Cost13.CoverOnly.coverChecked')\n"+key)
    else:
        s='import AK3Cap13CoverChecked\n'+s.replace('simp only [allBuckets,List.mem_append]','simp only [allBuckets,List.mem_append,or_assoc]').replace('theorem bucketCover : leaves [] 6 = allBuckets := by decide +kernel','theorem bucketCover : leaves [] 6 = allBuckets := AK3.Cost13.CoverOnly.coverChecked')
    path.write_text(s,encoding='utf8')

