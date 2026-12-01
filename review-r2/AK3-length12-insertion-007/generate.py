"""Generate candidate receipts. Outputs are untrusted until checked by Lean."""
from pathlib import Path
import sys, json, time
H=Path(__file__).resolve().parent
P=H/'generator_inputs'
sys.path.insert(0,str(P))
exec((P/'size_selected.py').read_text(encoding='utf-8-sig').split("cnt=Counter()")[0].replace("ROOT=Path(__file__).resolve().parent","ROOT=P"))
from collections import defaultdict,Counter
def fmt(w):return '['+','.join(map(str,w))+']'
def prods(ps):
    x=z=0
    for a,b in ps:x,z=M[x][a],M[b][z]
    return x,I[z]
def recipe(w):
    if not stays(w):return ['p']
    ll=leaves(w,range(len(combo)))
    out=[]
    for r in (4,10,16,22,28):
        ps=funcs[2][r](ll)
        x,z=prods(ps)
        if not starts[x][z]:out.append('t');continue
        x,z=prods(ps[:6])
        if not starts[M[x][4]][M[z][4]]:out.append('l');continue
        assert test(2,r,ll)
        ps=funcs[3][r](ll)
        x,z=prods(ps)
        if not starts[x][z]:out.append('u');continue
        if not test(3,r,ll):out.append(('v',ps));continue
        x,z=prods(funcs[4][r](ll))
        assert not starts[x][z]
        out.append('f')
    return out
buckets={}
stats=Counter()
def dfs(w,s,t):
    if len(w)==6: buckets[w]=[]
    if len(w)==12:
        if F0[s]&1 and F1[t]&16:
            rec=recipe(w)
            stats.update(m if isinstance(m,str) else m[0] for m in rec)
            buckets[w[-6:]].append((tuple(A[i] for i in w),rec))
        return
    for c in range(4):
        if w and c==(w[0]^1):continue
        dfs((c,)+w,E0[s][c],E1[t][c])
dfs((),0,0)
def name(i):return f'AK3Cap13Shard{i:04}'
preamble="""import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0
"""
def out(name,content):
    (H/(name+'.lean')).write_text(content,encoding='utf-8')
def decl(i,j,w,rec):
    nw=f'w{i}_{j}'
    s=f'private def {nw} : List Int := {fmt(w)}\n'
    s+=f'private theorem k{i}_{j} : ClosedSkeleton12 {nw} := by\n'
    if rec==['p']:return s+'  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩\n'
    s+='''  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
'''
    for r,m in zip((4,10,16,22,28),rec):
        ps=None
        if isinstance(m,tuple):m,ps=m
        s+='  · rw [h]\n    '
        if m in 'tl':s+=f'exact Or.inl ({"rejects_sound" if m=="t" else "fastLinkRejects_sound"} {nw} {r} (by decide +kernel))\n'
        if m=='u':s+=f'exact Or.inr (Or.inl (product_tag_reject_sound (readPairs {nw} {r} gates3 roots3) links3 (by decide +kernel)))\n'
        if m=='v':
            rr='['+','.join(f'(code {a},code {b})' for a,b in ps)+']'
            s+=f'right; left\n    change testPairs (readPairs {nw} {r} gates3 roots3) links3 = false\n    have hp : readPairs {nw} {r} gates3 roots3 = {rr} := by decide +kernel\n    rw [hp] <;> decide +kernel\n'
        if m=='f':s+=f'exact Or.inr (Or.inr (fifth_pilot_table_rejected ({nw},{r}) (by decide)))\n'
    return s
assert len(buckets)==972 and sum(map(len,buckets.values()))==11742, (len(buckets),stats)
manifest=[]
for i,(b,items) in enumerate(buckets.items()):
    s=preamble+f'\ndef suffix{i} : List Int := {fmt([A[c] for c in b])}\n'
    for j,(w,rec) in enumerate(items):s+=decl(i,j,w,rec)
    s+=f'def bucket{i} : List (List Int) := ['+','.join(f'w{i}_{j}' for j in range(len(items)))+']\n'
    s+=f'private theorem cov{i} : dfaShardWords suffix{i} 6 = bucket{i} := by decide +kernel\n'
    s+=f'theorem close{i} (v : List Int) (hv : v ∈ dfaShardWords suffix{i} 6) : ClosedSkeleton12 v := by\n  rw [cov{i}] at hv\n  simp only [bucket{i},List.mem_cons,List.not_mem_nil,or_false] at hv\n'
    if items:
        if len(items)>1:s+='  rcases hv with '+'|'.join(['hv']*len(items))+'\n'
        for j in range(len(items)):s+=f'  '+('· ' if len(items)>1 else '')+f'exact hv.symm ▸ k{i}_{j}\n'
    else:s=s.replace('  simp only [bucket'+str(i)+',List.mem_cons,List.not_mem_nil,or_false] at hv\n','  simp [bucket'+str(i)+'] at hv\n')
    out(name(i),s+f'#print axioms close{i}\nend AK3.Cost13.Batch\n')
    manifest.append({'id':i,'name':name(i),'suffix':[A[c] for c in b],'counts':dict(Counter(x if isinstance(x,str) else x[0] for _,rec in items for x in rec)),'words':len(items)})
groups=[]
for g,start in enumerate(range(0,len(manifest),27)):
    ids=[x['id'] for x in manifest[start:start+27]]
    gn=f'AK3Cap13Group{g:02}';groups.append(gn)
    s=''.join('import '+name(i)+'\n' for i in ids)+preamble.split('\n\n',1)[1]
    s+=f'def group{g} : List (List Int) := ['+','.join(f'suffix{i}' for i in ids)+']\n'
    s+=f'theorem groupClose{g} (b v : List Int) (hb : b ∈ group{g}) (hv : v ∈ dfaShardWords b 6) : ClosedSkeleton12 v := by\n'
    s+=f'  simp only [group{g},List.mem_cons,List.not_mem_nil,or_false] at hb\n  rcases hb with '+'|'.join(['h']*len(ids))+'\n'
    s+=''.join(f'  · subst b; exact close{i} v hv\n' for i in ids)
    out(gn,s+'end AK3.Cost13.Batch\n')
s=''.join('import '+x+'\n' for x in groups)+preamble.split('\n\n',1)[1]+'open AK3.LabelReplay.Grounding\n'
s+='def allBuckets : List (List Int) := '+' ++ '.join(f'group{i}' for i in range(len(groups)))+'\n'
s+='theorem bucketCover : leaves [] 6 = allBuckets := by decide +kernel\n'
s+='''theorem original_requires_cost13_kernel (j : Int) (d : B) (w : List AK3.FactorLower.Signed)
    (sol : compareZ j d = target (liftedInput w)) : 13 ≤ (reducedInput w).length := by
  apply original_requires_cost13_of_selected 6 (by decide) _ j d w sol
  intro b hb v hv
  rw [bucketCover] at hb
  simp only [allBuckets,List.mem_append] at hb
'''
# append is right associative; the rcases pattern is right-associated.
s+='  rcases hb with '+'|'.join(['h']*len(groups))+'\n'
s+=''.join(f'  · exact groupClose{i} b v h hv\n' for i in range(len(groups)))
out('AK3Cap13BatchDone',s+'#print axioms original_requires_cost13_kernel\nend AK3.Cost13.Batch\n')
(H/'manifest.json').write_text(json.dumps({'shards':manifest,'groups':groups,'counts':dict(stats)},indent=2),encoding='utf-8')
print('shards',len(buckets),'words',sum(map(len,buckets.values())),'decisions',dict(stats),flush=True)

