$ErrorActionPreference='Stop'
$d=$PSScriptRoot
$out=Join-Path $d 'object'
$manifest=Get-Content -LiteralPath "$d\packs.json" -Raw | ConvertFrom-Json
function Confirm-Receipt([string]$n) {
  $p=Join-Path $out "$n.pass.json"
  if(!(Test-Path -LiteralPath $p)){return $false}
  try{
    $r=Get-Content -LiteralPath $p -Raw | ConvertFrom-Json
    return $r.source_sha256 -eq (Get-FileHash -LiteralPath "$d\$n.lean").Hash -and $r.object_sha256 -eq (Get-FileHash -LiteralPath "$out\$n.olean").Hash
  }catch{return $false}
}
$checked=@($manifest.packs | Where-Object { Confirm-Receipt $_.name })
$old=@($manifest.reuse | Where-Object { Confirm-Receipt ("AK3Cap13Shard{0:d4}" -f $_) })
$groups=@($manifest.groups | Where-Object { Confirm-Receipt $_ })
$status=$null
try{$status=Get-Content -LiteralPath "$out\status.json" -Raw | ConvertFrom-Json}catch{}
$lockFree=$true
if(Test-Path -LiteralPath "$out\runner.lock"){
  try{$f=[IO.File]::Open("$out\runner.lock",[IO.FileMode]::Open,[IO.FileAccess]::Read,[IO.FileShare]::None); $f.Dispose()}catch [IO.IOException]{$lockFree=$false}
}
$audit=$null
if(Confirm-Receipt 'AK3Cap13PackDone'){$audit=Get-Content -LiteralPath "$out\AK3Cap13PackDone.log" | Select-String -Pattern 'original_requires_cost13_kernel.*depends on axioms'}
[ordered]@{
  checked_packs=$checked.Count; checked_shards=($checked.Count*4+$old.Count); total_shards=972; checked_groups=$groups.Count
  cover_checked=(Confirm-Receipt 'AK3Cap13CoverChecked'); status=$status; lock_held=(-not $lockFree)
  final_axiom_audit= if($audit){$audit.Line}else{$null}
} | ConvertTo-Json -Depth 4

