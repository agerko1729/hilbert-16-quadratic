import BeaconShallow261
import BeaconProfile261
import BeaconTone261
open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
variable {F:ℝ→ℝ} {n:ℝ}
theorem Rise.mix (h₁:Rise w) (h₂:Rise F) (hs:0<s) (ht:0≤t):Rise (fun y=>s*w y+t*F y):=by
  refine ⟨fun y hy=>(analyticAt_const.mul (h₁.1 y hy)).add (analyticAt_const.mul (h₂.1 y hy)),fun y hy=>?_⟩
  rw [step_pair h₁.1 h₂.1 2 hy,step_pair h₁.1 h₂.1 3 hy]
  exact ⟨add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hs (h₁.2 _ hy).1) (mul_nonpos_of_nonneg_of_nonpos ht (h₂.2 _ hy).1.le),
    add_pos_of_pos_of_nonneg (mul_pos hs (h₁.2 _ hy).2) (mul_nonneg ht (h₂.2 _ hy).2.le)⟩
def light (p:Params) (t y:ℝ):=first p y+(-t)*discard p.q y
theorem breeze (hl:-(1/2)<q) (hq:q<0):∃ t> (0:ℝ),∃ δ> (0:ℝ),δ≤t/32 ∧
    ∀ p:Params,p.q=q→4≤p.A→0<p.C→0≤p.α→0≤p.β→p.β<δ→Rise (light p t):=by
  obtain ⟨s,hs,hu⟩:=shade_rise hq
  have hb:=ticker_pos hl hq
  let t:=ticker q*(-q)/7
  have ht:0<t:=div_pos (mul_pos hb (neg_pos.mpr hq)) (by norm_num)
  refine ⟨t,ht,min (t/32) (ticker q/s),lt_min (by positivity) (by positivity),min_le_left ..,?_⟩
  intro p he hA hc hα hβ hd
  subst q
  rw [lt_min_iff,lt_div_iff₀ hs] at hd
  have hk:0<1+p.q:=by linarith
  have hj:0<1-p.q:=by linarith
  have ha:0<p.A:=by linarith
  let v:=ticker p.q*(p.A-1)-p.β*s
  have hh:ticker p.q<v:=by
    unfold v
    linarith only [hd.2,hb,mul_le_mul_of_nonneg_left hA hb.le]
  have hm:6*t<v*(-p.q):=by
    have he:7*t=ticker p.q*(-p.q):=by unfold t;ring
    linarith only [mul_lt_mul_of_pos_right hh (neg_pos.mpr hq),ht,he]
  have hsoft:=soft_rise hl hq (hb.trans hh) ht.le hm
  have h₀:Shape 1 (ray (1+p.q)):=ray_shape (by linarith) (by simpa using hk)
  have h₂:Rise (down (p.q-1)):=(down_shape (by linarith)).rise
  have h₃:Rise (active p.q p.A):=(active_shape ha hq hk).rise
  have hr:=(((h₀.rise.mix h₂ (mul_pos hj hc) (mul_pos hb ha).le).mix h₃ one_pos hα).mix hu one_pos hβ).mix hsoft one_pos zero_le_one
  convert hr using 1
  funext y
  dsimp only [light,first,plain,down,weakShade,soft,v]
  rw [ticker_eq];ring

theorem Tone.energy (b:Tone p w n) (hA:4≤p.A) (ha:0<p.α) (hb:0<p.β) (ht:p.β<t/32):
    t/64*(1+p.A)*p.α*residue p.q p.A w<p.β*load p.q w (light p t):=by
  have h₀:=b.hp.apos
  have hl:=b.hp.lower
  have hq:=b.hp.upper
  have h₁:p.A/8< inn p.q p.A:=by unfold inn;nlinarith only [hA,hl,mul_lt_mul_of_pos_left hl h₀]
  have h₂:out p.q p.A<2*p.A:=by unfold out;nlinarith only [hA,hl,mul_lt_mul_of_pos_left hl h₀]
  have ho:0<out p.q p.A:=by unfold out;nlinarith only [hA,hq,mul_neg_of_pos_of_neg h₀ hq]
  have hv:ray p.q p.A≤1:=Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hq.le
  have ht':0<t:=by linarith
  have h₃:t/32*out p.q p.A<t*inn p.q p.A-p.β*ray p.q p.A*out p.q p.A:=by
    have h₄:p.β*ray p.q p.A<t/32:=(mul_le_of_le_one_right hb.le hv).trans_lt ht
    linarith only [mul_lt_mul_of_pos_right h₄ ho,mul_lt_mul_of_pos_left h₂ ht',mul_lt_mul_of_pos_left h₁ ht']
  have h₅:t/64*(1+p.A)*out p.q p.A<p.A*(t*inn p.q p.A-p.β*ray p.q p.A*out p.q p.A):=by
    linarith only [mul_lt_mul_of_pos_left h₃ h₀,mul_pos (mul_pos ht' ho) (by linarith only [hA]:0<p.A-1)]
  unfold light
  rw [b.sound.add (v:=first p) (k:=fun y=>(-t)*discard p.q y) (reg_first p) (by intro y hy;unfold discard;fun_prop (disch:=positivity)),Sound.mul]
  have he:=b.test (unit p b.hp)
  change load p.q w (first p)+p.α*ray (1+p.q) p.A*residue p.q p.A w=0 at he
  rw [join_ray h₀] at he
  apply (mul_lt_mul_iff_left₀ ho).mp
  linarith only [mul_lt_mul_of_pos_right h₅ (mul_pos ha b.r),congrArg (· * t) b.shaded,congrArg (· * (out p.q p.A*p.β)) he]

end Chambers.Rock.Beacon
