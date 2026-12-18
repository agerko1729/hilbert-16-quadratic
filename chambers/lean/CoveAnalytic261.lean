import CoveStrip261

/-! Smoothness of both changes of chart through
    the simultaneous affine degeneracy. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
variable {b:Plane}
def transform (s:Plane×Plane):Plane:=(Z s.1 s.2,G s.1 s.2)
def boost (s:Plane×Plane):=scale s.1 s.2
def abscissa (s:Plane×Plane):=coordX s.1 s.2
def ordinate (s:Plane×Plane):=coordY s.1 s.2
namespace Square
variable (h:Square b)
include h
theorem near:∀ᶠ w in 𝓝 b,Square w:=by
  exact (continuousAt_fst.eventually_mem (isOpen_Ioo.mem_nhds h.1)).and
    (continuousAt_snd.eventually_mem (isOpen_Ioo.mem_nhds h.2))
theorem regular:ContDiffAt ℝ ω X b:=by
  have h₁:=h.den
  have h₂:=sub_pos.mpr h.2.2
  unfold X D
  fun_prop (disch:=positivity)
theorem smooth:ContDiffAt ℝ ω K b:=by have ht:=h.regular;unfold K;fun_prop
theorem curv:ContDiffAt ℝ ω Q b:=by
  have ht:=h.regular
  have hn:1+(2-b.2)*X b≠0:=h.scale.ne'
  unfold Q L;fun_prop (disch:=assumption)
theorem interval:ContDiffAt ℝ ω T b:=by
  have ht:=h.curv
  have hn:=h.qp
  unfold T;fun_prop (disch:=positivity)
theorem distance:ContDiffAt ℝ ω n b:=by have ht:=h.interval;unfold n;fun_prop
theorem full:ContDiffAt ℝ ω A b:=by
  have ht:=h.interval
  have hp:=h.1.1
  unfold A;fun_prop (disch:=positivity)
theorem connection:ContDiffAt ℝ ω C b:=by
  have ht:=h.interval
  have he:=h.regular
  have hv:=h.curv
  have hd:=h.distance
  have hh:=h.pos
  have hp:=h.width
  unfold C;fun_prop (disch:=positivity)
theorem plan_smooth:AnalyticAt ℝ map b:=by
  apply ContDiffAt.analyticAt
  have hq:=h.curv
  have ht:=h.interval
  have ha:=h.full
  have hc:=h.connection
  have hn:=h.distance
  have hp:=h.width
  have he:ContDiffAt ℝ ω E b:=by unfold E;fun_prop (disch:=positivity)
  have hj:ContDiffAt ℝ ω J b:=by unfold J;fun_prop
  exact (hq.prodMk hc).prodMk (ha.prodMk (he.prodMk hj))
end Square
namespace Chart
variable (h:Chart b)
include h
theorem near:∀ᶠ w in 𝓝 b,Chart w:=by
  have he:=h.1.den
  have hp:ContinuousAt (fun b:Plane=>edge b.1) b:=by unfold edge;fun_prop (disch:=positivity)
  exact h.1.near.and (hp.eventually_lt h.1.smooth.continuousAt h.2)
theorem radial:ContDiffAt ℝ 2 r b:=(h.1.regular.of_le (by simp)).sqrt h.1.pos.ne'
theorem expansion_smooth:ContDiffAt ℝ 2 W b:=by
  have ha:=h.1.full.of_le (by simp: (2:WithTop ℕ∞)≤ω)
  have ht:=h.1.interval.of_le (by simp: (2:WithTop ℕ∞)≤ω)
  have hn:=h.1.distance.of_le (by simp: (2:WithTop ℕ∞)≤ω)
  have hr:=h.radial
  exact (((ha.add hn).mul ht).div (hn.mul hr) (mul_pos h.1.width h.rp).ne')
theorem coordinates (m:Plane):ContDiffAt ℝ 2 abscissa (b,m) ∧ ContDiffAt ℝ 2 ordinate (b,m):=by
  have ha:=h.1.full.of_le (by simp: (2:WithTop ℕ∞)≤ω)
  have ht:=h.1.interval.of_le (by simp: (2:WithTop ℕ∞)≤ω)
  have hn:=h.1.distance.of_le (by simp: (2:WithTop ℕ∞)≤ω)
  have hr:=h.radial
  have hw:=h.expansion_smooth
  have hp:ContDiffAt ℝ 2 P b:=ha.add hn
  have hx:=h.1.regular.of_le (by simp: (2:WithTop ℕ∞)≤ω)
  have hm:ContDiffAt ℝ 2 M b:=by unfold M;fun_prop
  have hl:ContDiffAt ℝ 2 L b:=by unfold L;fun_prop
  have hw':=h.wp.ne'
  have hp':=h.pp.ne'
  have hl':=h.1.scale.ne'
  constructor
  · unfold abscissa coordX U V;fun_prop (disch:=assumption)
  unfold ordinate coordY U V;fun_prop (disch:=assumption)
theorem smooth (hm:coordX b m<1):ContDiffAt ℝ 2 transform (b,m) ∧ ContDiffAt ℝ 2 boost (b,m):=by
  obtain ⟨hx,hy⟩:=h.coordinates m
  have hr:=h.radial
  have ha:ContDiffAt ℝ 2 a b:=by unfold a d;fun_prop
  have hw:=h.expansion_smooth
  have hk:=h.1.smooth.of_le (by simp: (2:WithTop ℕ∞)≤ω)
  have hd:1-abscissa (b,m)≠0:=(sub_pos.mpr hm).ne'
  have ht:=h.ap.ne'
  have hz:ContDiffAt ℝ 2 (fun s:Plane×Plane=>a s.1*ordinate s/(1-abscissa s)) (b,m):=by fun_prop (disch:=assumption)
  constructor
  · exact hz.prodMk (show ContDiffAt ℝ 2 (fun s:Plane×Plane=>K s.1/(1-abscissa s)) (b,m) by fun_prop (disch:=assumption))
  change ContDiffAt ℝ 2 (fun s:Plane×Plane=>W s.1*(1-abscissa s)*(a s.1*ordinate s/(1-abscissa s)+s.1.1)/a s.1) (b,m)
  fun_prop (disch:=assumption)
end Chart
end Chambers.Sct.Jump.Shoal.Cove
