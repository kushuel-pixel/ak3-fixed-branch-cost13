from pathlib import Path
import json,re
p=Path(__file__).resolve().parent
m=json.loads((p/'packs.json').read_text(encoding='utf-8-sig'))
ids=sorted(m['reuse']+sum([x['ids'] for x in m['packs'][:2]],[]))
s=(p/'AK3Cap13Three.lean').read_text(encoding='utf-8-sig')
pre=''.join('import AK3Cap13Shard%04d\n'%i for i in m['reuse'])+'import AK3Cap13Pack000\nimport AK3Cap13Pack001\n'
s=re.sub(r'^(import [^\n]*\n)+',pre,s,count=1)
s=s.replace('threeSuffixes','pilotPackSuffixes').replace('close_three','close_pilot_packs').replace('no_solution_three_suffixes','no_solution_pilot_pack_suffixes')
s=re.sub(r'def pilotPackSuffixes : List \(List Int\) := \[.*?\]', 'def pilotPackSuffixes : List (List Int) := ['+','.join(f'suffix{i}' for i in ids)+']',s)
start=s.index('  rcases hb with ')
end=s.index('\ntheorem no_solution_pilot_pack_suffixes',start)
s=s[:start]+'  rcases hb with '+'|'.join(['h']*len(ids))+'\n'+''.join(f'  · subst b; exact close{i} v hv\n' for i in ids)+s[end:]
(p/'AK3Cap13PilotPacks.lean').write_text(s,encoding='utf8')

