param([string]$BaselineReplay='', [int]$Start=0,[int]$Count=3,[int[]]$Ids=@(),[switch]$Prepare,[switch]$CheckPilot,[switch]$CheckSuffixOrder,[switch]$CheckBatchPilot,[switch]$CheckCover,[switch]$Finalize)
$ErrorActionPreference='Stop'
$d=$PSScriptRoot
$base=Split-Path $d
$replay=if ($BaselineReplay) {(Resolve-Path -LiteralPath $BaselineReplay).Path} else {Join-Path $base 'replay'}
$out=Join-Path $d 'object'
New-Item -ItemType Directory -Force -Path $out | Out-Null
$deps=Get-ChildItem "$replay\.lake\packages" -Directory | ForEach-Object {Join-Path $_.FullName '.lake/build/lib/lean'}
$extra=@((Join-Path $base 'AK3-length12-insertion-006'),(Join-Path $base 'AK3-length12-insertion-005'),(Join-Path $base 'AK3-length12-insertion-004'),(Join-Path $base 'AK3-length12-lean-001'))
$env:LEAN_PATH=(@($out) + $extra + @((Join-Path $replay 'replay-build')) + @($deps)) -join ';'
$lock=[IO.File]::Open((Join-Path $out 'runner.lock'),[IO.FileMode]::OpenOrCreate,[IO.FileAccess]::ReadWrite,[IO.FileShare]::None)
$manifest=Get-Content -Raw -LiteralPath "$d\packs.json" | ConvertFrom-Json
if ($Start -lt 0 -or $Count -lt 0 -or $Start+$Count -gt $manifest.packs.Count) { throw 'Invalid shard range' }
function Build([string]$n,[bool]$skip) {
  $src=Join-Path $d "$n.lean"
  $obj=Join-Path $out "$n.olean"
  $log=Join-Path $out "$n.log"
  $receipt=Join-Path $out "$n.pass.json"
  $hash=(Get-FileHash -LiteralPath $src).Hash
  if ($skip -and (Test-Path -LiteralPath $receipt) -and (Test-Path -LiteralPath $obj)) {
    $r=Get-Content -Raw -LiteralPath $receipt | ConvertFrom-Json
    if($r.source_sha256 -eq $hash -and $r.object_sha256 -eq (Get-FileHash -LiteralPath $obj).Hash){
      Write-Output "REUSE $n"; return
    }
  }
  Write-Output "START $n"
  @{name=$n;state='running';utc=[DateTime]::UtcNow.ToString('o')} | ConvertTo-Json -Compress | Set-Content -LiteralPath "$out\status.json"
  $sw=[Diagnostics.Stopwatch]::StartNew()
  & lean -j1 -s 65536 -M 3072 '-DElab.async=false' "--root=$d" -o $obj $src 2>&1 | Tee-Object -FilePath $log
  $ec=$LASTEXITCODE
  if ($ec -ne 0) {
    @{name=$n;state='failed';exit_code=$ec;utc=[DateTime]::UtcNow.ToString('o')} | ConvertTo-Json -Compress | Set-Content -LiteralPath "$out\status.json"
    throw "$n exited $ec"
  }
  if((Select-String -LiteralPath $log -Pattern 'sorryAx|native_decide|has sorry' -Quiet)){throw "$n contains disallowed axiom output"}
  if(($n -like '*Pack*' -or $n -like '*Done') -and -not (Select-String -LiteralPath $log -Pattern 'depends on axioms:' -Quiet)){throw "$n audit missing"}
  @{name=$n;source_sha256=$hash;object_sha256=(Get-FileHash -LiteralPath $obj).Hash;elapsed=$sw.Elapsed.TotalSeconds;utc=[DateTime]::UtcNow.ToString('o')} | ConvertTo-Json -Compress | Set-Content -LiteralPath $receipt
  Write-Output "PASS $n $($sw.Elapsed.TotalSeconds)s"
  @{name=$n;state='passed';utc=[DateTime]::UtcNow.ToString('o')} | ConvertTo-Json -Compress | Set-Content -LiteralPath "$out\status.json"
}
Push-Location $replay
try {
  if($Prepare){
    foreach($n in @('AK3PSLSevenData','AK3Length12Bridge','AK3Length12Shards','AK3PSLSevenGeneric','AK3Cost13Selected','AK3Cost13FifthPilot')){
      Build $n $false
    }
  }
  if($Ids.Count -gt 0){
    foreach($i in $Ids){
      if($i -lt 0 -or $i -ge $manifest.packs.Count){throw "Invalid shard $i"}
      Build $manifest.packs[$i].name $true
    }
  } else {
    for($i=$Start; $i -lt $Start+$Count; $i++){Build $manifest.packs[$i].name $true}
  }
  if($CheckPilot){
    Build 'AK3Cap13Three' $false
  }
  if($CheckSuffixOrder){Build 'AK3Cap13SuffixOrder' $false}
  if($CheckBatchPilot){Build 'AK3Cap13PilotPacks' $false}
  if($CheckCover -or $Finalize){
    Build 'AK3Cap13CoverDepth' $false
    Build 'AK3Cap13CoverChecked' $false
  }
  if($Finalize){
    foreach($x in $manifest.packs){Build $x.name $true}
    foreach($g in $manifest.groups){Build $g $false}
    Build 'AK3Cap13PackDone' $false
  }
} finally {Pop-Location; $lock.Dispose()}




