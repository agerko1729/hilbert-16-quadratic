import SkiesJetMove261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet.Patch
open Chambers.Affine Wheel Sct.Hold.Wall
variable {p m u:ℝ} {x:Patch} {f:ℝ→Patch} {E:Sct.Base} {N:Matrix2}
theorem Terrain.rates (hx:Terrain p x) (hf:Moves hx.toBase (-1) f)
    (he:HasDerivAt (sec p ∘ f) E 0) (hn:HasDerivAt (map p ∘ f) N 0)
    (hu:HasDerivAt (w p ∘ f) u 0):hx.toBase.table.Rate E N u:=by
  constructor
  · have hl:HasDerivAt (fun t=>(map p (f t)).1) N.1 0:=hn.fst
    have hj:=hl.unique ((hf.dB.sub_const 1).neg.prodMk hf.z'.neg)
    rw [show act N (1,0)=N.1 by ext <;> simp [act],hj]
    change (-(-1*_),-(-1*_/x.2.1^2))=(_, _/x.2.1^2)
    simp only [neg_one_mul,neg_div,neg_neg]
  intro z
  have ha:HasDerivAt (fun t=>act (map p (f t)) z) (act N z) 0:=by
    simpa only [act_zero,add_zero,comp_apply] using act_moving hn (hasDerivAt_const 0 z)
  have hb:=hf.change ha
  have hd:=hu.smul (act_moving hn (vel_diff he z))
  have hm:(fun t=>G p (f t) (act (map p (f t)) z))=ᶠ[𝓝 0]
      (fun t=>w p (f t) • act (map p (f t)) (vel (sec p (f t)).W z)):=by
    filter_upwards [(hf.val ▸ hf.go.continuousAt.tendsto).eventually hx.near] with t ht
    rw [g_eq ht.toBase];exact ht.toBase.table.eqn ht.toBase.aligned _
  have hj:=hb.unique (hd.congr_of_eventuallyEq hm)
  simp only [comp_apply,hf.val] at hj
  rw [add_comm (u • _)];exact hj
def line (x v:Patch) (t:ℝ):=x+t • v
@[simp] theorem line_zero (x v:Patch) : line x v 0=x:=by simp [line]
theorem line_deriv (x v:Patch) : HasDerivAt (line x v) v 0:=by
  unfold line;simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
theorem Base.motion (hx:Base p x) (m:ℝ):Moves hx m (line x (m • hx.table.drive)):=
  ⟨line_zero ..,line_deriv ..⟩
def Terrain.back (hx:Terrain p x):= (-1:ℝ) • hx.toBase.table.drive
def Terrain.pull (hx:Terrain p x):=fderiv ℝ (sec p) x hx.back
theorem Terrain.settled (hx:Terrain p x):
    hx.toBase.table.Rate hx.pull (fderiv ℝ (map p) x hx.back) (fderiv ℝ (w p) x hx.back):=by
  have hf:=hx.toBase.motion (-1)
  obtain ⟨hg,hn,hu⟩:=hx.toBase.smooth
  apply hx.rates hf
  · exact (hg.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hf.go hf.val.symm
  · exact (hn.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hf.go hf.val.symm
  exact (hu.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hf.go hf.val.symm

variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
def slope (F:Patch→V) (x v:Patch) (z:Patch×ℝ):V:=
  if 0<z.2 then z.2⁻¹ • (F (line z.1 v z.2)-F z.1) else fderiv ℝ F x v
theorem slopes {F:Patch→V} (v:Patch) (h:ContDiffAt ℝ 1 F x):
    Tendsto (slope F x v) (𝓝 (x,0)) (𝓝 (fderiv ℝ F x v)):=by
  apply Metric.tendsto_nhds.mpr
  intro a ha
  let c:=a/(‖v‖+1)
  have hc:0<c:=div_pos ha (by positivity)
  have he:c*‖v‖<a:=calc
    _<c*(‖v‖+1):=mul_lt_mul_of_pos_left (lt_add_one _) hc
    _=a:=div_mul_cancel₀ _ (by positivity)
  have ht:Tendsto (fun z:Patch×ℝ=>(line z.1 v z.2,z.1)) (𝓝 (x,0)) (𝓝 (x,x)):=by
    have hh:Continuous (fun z:Patch×ℝ=>(line z.1 v z.2,z.1)):=by unfold line;fun_prop
    simpa only [line_zero] using hh.tendsto (x,0)
  filter_upwards [ht.eventually ((h.hasStrictFDerivAt one_ne_zero).isLittleO.bound hc)] with z hz
  unfold slope;split_ifs with hp
  swap
  · rwa [dist_self]
  change ‖F (line z.1 v z.2)-F z.1-fderiv ℝ F x (line z.1 v z.2-z.1)‖≤c*‖line z.1 v z.2-z.1‖ at hz
  rw [show line z.1 v z.2-z.1=z.2 • v by unfold line;abel,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hp] at hz
  rw [dist_eq_norm]
  apply lt_of_mul_lt_mul_left _ hp.le
  calc
    _=‖z.2 • (z.2⁻¹ • (F (line z.1 v z.2)-F z.1)-fderiv ℝ F x v)‖:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    _≤c*(z.2*‖v‖):=by rw [smul_sub,smul_smul,mul_inv_cancel₀ hp.ne',one_smul];exact hz
    _<z.2*a:=by linarith only [mul_lt_mul_of_pos_left he hp]
end Chambers.Skies.Median.Jet.Patch