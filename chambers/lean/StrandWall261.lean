import StrandPanel261
import SctJumpFree261

/-! Only the opposite minimum has to
    be raised to remove all lower contacts. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

open Confinement
open ChamberResponse (stationary)
variable {p:Params} {v:Site} {x y:ℝ} {X:Column}
def Wall (p:Params) (z:ℝ):=0<z ∧ p.R (-z)=0
theorem Wall.at_min (h:Wall p y) (hw:Well p):deriv p.R (-y)=0:=by
  have hi:IsLocalMin p.R (-y):=by
    filter_upwards [Iio_mem_nhds (neg_neg_of_pos h.1)] with z hz
    exact h.2.trans_le (hw.opposite z hz)
  exact hi.deriv_eq_zero
theorem Wall.balance (h:Wall p y) (hw:Well p):2*p.C*y^4-p.e*y^3+c₁ p*y=2*c₂ p:=by
  have he:=h.at_min hw
  have hy:=h.1.ne'
  rw [(slope_deriv p (neg_ne_zero.mpr hy)).deriv,Confinement.slope] at he
  field_simp at he
  linarith only [he]
theorem Wall.unique (h:Wall p y) (hw:Well p) (k:Wall p x):y=x:=by
  have hp:=estimates _ hw.bound
  have hn{y z:ℝ}(h:Wall p y) (k:Wall p z) (he:y<z):False:=by
    have h₁:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1.le he.le 4) hw.mode.2.1.le
    have h₂:=mul_le_mul_of_nonpos_left (pow_le_pow_left₀ h.1.le he.le 3) hp.1.le
    have hh:=mul_lt_mul_of_pos_left he hp.2.2.1
    linarith only [h.balance hw,k.balance hw,h₁,h₂,hh]
  exact le_antisymm (le_of_not_gt (hn k h)) (le_of_not_gt (hn h k))

def changeR (p:Params) (X:Column) (y:ℝ):=X.A*stationary p y+X.e*y+X.j
def Inward (p:Params) (X:Column):=∀ z,Wall p z → 0<changeR p X (-z)
theorem Wall.inward (h:Wall p y) (hw:Well p) (hd:0<changeR p X (-y)):Inward p X:=by
  intro z hz;rw [←h.unique hw hz];exact hd
private theorem ratio (hy:y≠0) (t:ℝ):
    (move p X t).R y=p.R y+t*changeR p X y+t^2*X.A^2*(p.t/y+p.q*p.t^2/y^2):=by
  rw [(move p X t).R_expand hy,p.R_expand hy]
  unfold changeR stationary Params.t move
  dsimp only
  ring
private theorem swing (hq:0<v.1.1) (hy:y<0) (he:0<changeR (decode v) X y):
    ∀ᶠ z:(Site×ℝ)×ℝ in 𝓝 ((v,0),y),0<z.1.2 → (decode z.1.1).R z.2 < (decode (walk z.1.1 X z.1.2)).R z.2:=by
  let H (w:(Site×ℝ)×ℝ):=changeR (decode w.1.1) X w.2+
    w.1.2*X.A^2*((decode w.1.1).t/w.2+(decode w.1.1).q*(decode w.1.1).t^2/w.2^2)
  have ha:ContinuousAt H ((v,0),y):=by
    have hz:=hy.ne
    unfold H changeR stationary Params.t decode
    fun_prop (disch:=positivity)
  have hi:0<H ((v,0),y):=by simpa [H] using he
  filter_upwards [ha.eventually_const_lt hi,continuousAt_snd.eventually_lt_const hy] with z hz hy ht
  rw [walk_eq,ratio hy.ne]
  unfold H at hz
  linarith only [mul_pos ht hz]
theorem Inward.frees (hi:Inward (decode v) X) (h:(decode v).indefinite):Frees v (vector X):=by
  let go (z:Site×ℝ):=walk z.1 X z.2
  have motion:Continuous go:=by unfold go walk;fun_prop
  have hq : 0<v.1.1:=h.2.2.1
  have ht : Tendsto go (𝓝 (v,0)) (𝓝 v):=by simpa [go] using motion.tendsto (v,0)
  have hf:= (works hq).tendsto.comp ht
  obtain ⟨r,_,hr⟩:=Zeros.uniform_bound (leading_of_good_infinity (infinite_good h))
  have hg : ∀ᶠ z:Site×ℝ in 𝓝 (v,0),∀ m∈Metric.closedBall (0:Plane) r,
      Glean z.1 → 0<z.2 → m.2<0 → vel (F (go z)) m=0 → False:=by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro m _
    have hc : Continuous (fun z:Coeff×Plane=>vel z.1 z.2):=by unfold vel hom;fun_prop
    by_cases he : vel (F v) m=0
    swap
    · have hm : Tendsto (fun z:(Site×ℝ)×Plane=>(F (go z.1),z.2)) (𝓝 ((v,0),m)) (𝓝 (F v,m)):=
        (hf.comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto
      filter_upwards [hm.eventually (hc.continuousAt.eventually_ne he)] with z hz _ _ _ hh
      exact hz hh
    rcases lt_or_gt_of_ne (height h _ he) with hy|hy
    swap
    · filter_upwards [continuousAt_snd.snd.eventually_const_lt hy] with z hz _ _ hh
      exact (hz.not_gt hh).elim
    have hp : ContinuousAt (fun z:(Site×ℝ)×Plane=>(z.1,z.2.2)) ((v,0),m):=by fun_prop
    have hr:0<changeR (decode v) X m.2:=by
      simpa only [neg_neg] using hi (-m.2) ⟨neg_pos.mpr hy,by rw [neg_neg];exact (null h he).2⟩
    filter_upwards [hp.eventually (swing hq hy hr),continuousAt_fst.eventually (ht.eventually (range_near h))]
      with z hz hh ha hb hy he
    exact ((ha _ hy).trans_lt (hz hb)).ne' (null hh he).2
  change ∀ᶠ z:Site×ℝ in 𝓝 (v,0),Glean z.1 → 0<z.2 → Dry (go z)
  filter_upwards [hg,hf.eventually hr] with z hg hr ha hb y hy he
  let p:=decode (go z)
  have hh : vel (F (go z)) (p.xNull y,y)=0:=by
    change vel (Bautin.model p) _=0
    change p.R y=0 at he
    rw [←Ascend.evalu,p.field_nullcline hy.ne,he];rfl
  exact hg _ (hr hh) ha hb hy hh

end Chambers.Sct.Jump.Wire