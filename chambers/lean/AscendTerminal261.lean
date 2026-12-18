import AscendAdvance261
import AscendFocal261
import WeakExterior261

/-! At a weak mark with nonnegative first focal quantity, every
outer orbit is a strict attractor in the one-direction chart. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles One Confinement One.Stable
open Bautin (model)
variable {p : Params}

theorem Focused.terminal (h : Focused p) (hf : 0≤Hopf.first (model p) (vertex p)) : terminalTest p := by
  have hs : 0≤score p := nonneg_of_mul_nonneg_right
    (h.first ▸ mul_nonneg (pow_nonneg h.pos.le _) hf) h.range.1
  have ha := h.range.1
  have hk : 0<p.k := h.k
  have ht : level p=(p.q*p.A-p.k)/(p.k*(1+p.A)^2) := by
    unfold level Params.p
    field_simp
    unfold Params.k
    ring
  right;right
  rw [ht,div_le_div_iff₀ h.amplitude (by positivity)]
  unfold score at hs
  linarith only [hs]

theorem Focused.strict (h : Focused p) (hf : 0≤Hopf.first (model p) (vertex p))
    {G : Orbit} {P : ℝ → ℝ} {r : ℝ} (hg : G⊆upperHalfPlane) (hP : ReturnAt p.field G P r) :
    deriv P r<1 := by
  obtain ⟨_,_,d,he⟩ := Saddle.flights_of_return h.range hg hP
  rw [he,Real.exp_lt_one_iff,sub_neg]
  exact h.toRegularEnd.duration (h.terminal hf) (d.paired h.range)

theorem Focused.falls (h : Focused p) (hf : 0≤Hopf.first (model p) (vertex p))
    {m : Plane} {x : ℝ} (hc : Cross p m x) : deriv (Confinement.delta p.field m) x<0 := by
  by_contra! hn
  obtain ⟨_,_,_,hg,_,hr,hd⟩ := middle hc hn
  exact (h.strict hf hg hr).not_ge hd

theorem Focused.unique (h : Focused p) (hf : 0≤Hopf.first (model p) (vertex p))
    {m : Plane} (hy : 0<m.2) (he : p.field.eval m=0) : (p.field.nest m).encard≤1 := by
  apply (nest_hits p m).trans
  rw [encard_le_one_iff_subsingleton]
  have hpos {x y : ℝ} (hx : x∈hits p.field m) (hz : y∈hits p.field m) : ¬x<y := by
    intro hxy
    let u : Cross p m y := ⟨he,hy,hz.1,sub_eq_zero.mp hz.2⟩
    have hu := disk_return u.periodic u.surrounds he (horiz p) hz.1.pos u.launch_mem
    have hret (r : ℝ) (hr : r∈Icc x y) := hu r ⟨hx.1.pos.trans_le hr.1,hr.2⟩
    obtain ⟨r,hr,hh,hd⟩ := find_cross true (f:=Confinement.delta p.field m) hxy
      (fun t ht => ((hret t ht).regular he).1.sub analyticAt_id) ⟨hx.2.le,hz.2.ge⟩
    exact (h.falls hf ⟨he,hy,hret r hr,sub_eq_zero.mp hh⟩).not_ge hd
  exact fun _ hx _ hy => le_antisymm (le_of_not_gt (hpos hy hx)) (le_of_not_gt (hpos hx hy))

namespace Last
variable {E : ℝ} (h : Last p E) (hp : OneSide p) (he : E≤3*p.C)
include h hp he
theorem at_vertex : h.src=vertex h.chart :=
  (vertex_eq h.range h.zero h.upper (h.weak hp he)).1

theorem focused : Focused h.chart := by
  have hn := (vertex_eq h.range h.zero h.upper (h.weak hp he)).2
  have hd := (h.box.cap_zero h.range h.left.soft h.zero h.above).2
  rw [h.at_vertex hp he] at hd
  have ht := h.box.toRepresents.u_eq
  have ha := h.range.pos
  exact ⟨⟨h.range.hp,h.range.left,sub_pos.mpr h.range.right,hn,
    neg_pos.mp (ht ▸ h.B.u_pos),div_pos (h.box.opposite ⟨le_rfl,by norm_num⟩) (add_pos zero_lt_one ha)⟩,hd⟩

theorem simple (hf : 0≤Hopf.first (model h.chart) h.src) : Hopf.SimpleMark (model h.chart) h.src := by
  have hs := h.box.pure h.range h.left
  have hh := h.focused hp he
  rw [h.at_vertex hp he] at hf
  have h₀ : vel (model h.chart) h.src=0 := (evalu _ _).symm.trans h.zero
  refine ⟨h₀,hs _ h₀,(trace _ _).symm.trans (h.weak hp he),
    fun x hx => (hs x hx).ne',h.range.infinity,h.range.no_chain hs,?_,?_⟩
  · apply Capture.nonneutral_of_hyperbolic
    simp only [model_field]
    intro G hg
    have hz : ∃ z, h.chart.field.eval z=0 ∧ Surrounds G z := by
      obtain ⟨z,hz,hu,⟨T,hT,hp⟩,rfl⟩ := hg
      exact (show Loop h.chart.field from ⟨z,hz,hu,T,hT,hp⟩).encloses
    obtain ⟨z,hz,hu⟩ := hz
    rcases h.box.split_zero h.range h.left h.zero h.above hz with hv|rfl
    · exact h.box.back hg hz hv hu
    obtain ⟨s⟩ := Retention.section_exists hg
    exact ⟨_,_,s.return_at hg,(hh.strict hf (upper_orbit hg hu hz h.upper) (s.return_at hg)).ne⟩
  intro q hq _ ht
  rw [←evalu] at hq
  rw [←trace] at ht
  rcases h.box.split_zero h.range h.left h.zero h.above hq with hv|rfl
  · exact ((h.box.lower_zero h.range hq hv).2.2.ne ht).elim
  rfl

end Last
end Chambers.Ascend
