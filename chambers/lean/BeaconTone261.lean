import BeaconSpecial261
open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
variable {v k:ℝ→ℝ} {μ n:ℝ}
def K (v:ℝ→ℝ):=∀ x>0,ContinuousAt v x
namespace Sound
variable (b:Sound q w)
include b
theorem add (hv:K v) (hk:K k):load q w (fun y=>v y+k y)=load q w v+load q w k:=by
  unfold load
  rw [show blend q w (fun y=>v y+k y)=fun y=>blend q w v y+blend q w k y by funext y;unfold blend;ring]
  exact integral_add (b _ hv) (b _ hk)
omit b
theorem mul (s:ℝ):load q w (fun y=>s*v y)=s*load q w v:=by
  unfold load
  rw [show blend q w (fun y=>s*v y)=fun y=>s*blend q w v y by funext y;unfold blend;ring]
  exact integral_const_mul _ _
end Sound
theorem load_total:load q w (fun _=>1)=total q w:=by simp [load,blend,total]
theorem load_mean:load q w id=mean q w:=rfl
structure Tone (p:Params) (w:ℝ→ℝ) (n:ℝ):Prop where
  hp:Range p
  sound:Sound p.q w
  t:total p.q w=0
  m:mean p.q w=0
  r:0<residue p.q p.A w
  test:∀ c:Test p,load p.q w c.kernel+c.η*residue p.q p.A w=0
  pat:ChamberAscent.Pattern p.A n w
namespace Tone
variable (hhT:Tone p w n)
include hhT
theorem constant (x:ℝ):load p.q w (fun _=>x)=0:=by
  rw [show (fun _ :ℝ=>x)=(fun _=>x*1) by funext y;ring,Sound.mul (v:=fun _=>1) x,load_total,hhT.t,mul_zero]
theorem line (x y:ℝ):load p.q w (fun t=>x*t+y)=0:=by
  rw [hhT.sound.add (v:=fun t=>x*t) (k:=fun _=>y) (by intro s _;fun_prop) (by intro s _;fun_prop),
    hhT.constant,add_zero]
  change load p.q w (fun t=>x*id t)=0
  rw [Sound.mul,load_mean,hhT.m,mul_zero]
theorem shaded:p.β*out p.q p.A*load p.q w (discard p.q)= -p.A*p.α*inn p.q p.A*residue p.q p.A w:=by
  have he:=hhT.test (adjust p hhT.hp)
  change load p.q w (fun y=>P p*y+Q p+shadeGain p*discard p.q y)+poleGain p*residue p.q p.A w=0 at he
  have hk:K (fun y=>shadeGain p*discard p.q y):=by intro y hy;unfold discard;fun_prop (disch:=positivity)
  rw [hhT.sound.add (v:=fun y=>P p*y+Q p) (by intro y hy;fun_prop) hk,hhT.line,Sound.mul] at he
  have hd:=large hhT.hp
  unfold shadeGain poleGain at he
  field_simp at he
  linarith only [he]
theorem total (ho:0<out p.q p.A) (hi:0< inn p.q p.A) (ha:0≤p.α) (hm:hinge p≤μ):
    0≤load p.q w (full p μ):=by
  rw [show full p μ=(fun y=>first p y+(-μ*p.β)*discard p.q y) by funext y;unfold full first shadow;ring]
  have hk:K (fun y=>(-μ*p.β)*discard p.q y):=by intro y hy;unfold discard;fun_prop (disch:=positivity)
  rw [hhT.sound.add (reg_first p) hk,Sound.mul]
  have he:=hhT.test (unit p hhT.hp)
  change load p.q w (first p)+p.α*ray (1+p.q) p.A*residue p.q p.A w=0 at he
  rw [join_ray hhT.hp.apos] at he
  unfold hinge at hm
  have hh:=mul_le_mul_of_nonneg_right ((div_le_iff₀ hi).mp hm)
    (mul_nonneg (mul_nonneg hhT.hp.apos.le ha) hhT.r.le)
  apply nonneg_of_mul_nonneg_left _ ho
  nlinarith only [congrArg (· * μ) hhT.shaded,congrArg (· * out p.q p.A) he,hh]
end Tone

end Chambers.Rock.Beacon
