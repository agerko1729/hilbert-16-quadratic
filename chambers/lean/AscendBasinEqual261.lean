import AscendBasinRadii261

/-! At the critical ordinary focal coefficient all
nonzero returns strictly repel. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Saddle Confinement One.Stable
open Bautin (model)
variable {p : Params} {G : Orbit}

theorem Area.lower_slope (h : Area p) (hq : p.q<0) {y : ℝ} (hy : y<0) : Confinement.slope p y<0 := by
  have hc := h.negative_C hq
  have he : p.e<0 := by linarith only [h.force_end,mul_pos hc h.pos]
  have hu := div_pos h.c_pos (sq_pos_of_neg hy)
  have hv : Confinement.c₂ p<0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hq (sq_pos_of_pos h.pos)) (sq_pos_of_pos h.t_pos)
  have ha : y^3<0 := by rw [pow_succ];exact mul_neg_of_pos_of_neg (sq_pos_of_neg hy) hy
  unfold Confinement.slope
  linarith only [he,hu,mul_neg_of_pos_of_neg hc hy,div_pos_of_neg_of_neg (show 2*Confinement.c₂ p<0 by linarith) ha]

theorem Area.negative_simple (h : Area p) (hq : p.q<0) {m : Plane} (he : p.field.eval m=0)
    (hy : 0<m.2) (hd : 0<p.field.det m) : SimpleZeros (model p) := by
  intro z hz hz'
  rw [←evalu] at hz
  rw [←field_det,model_field] at hz'
  rcases (axis_zero h hz).1.lt_or_gt with hu|hu
  · rw [(axis_zero h hz).2.2.2.1] at hz'
    exact (mul_neg_of_pos_of_neg (neg_pos.mpr hu) (h.lower_slope hq hu)).ne hz'
  have hh := h.same hz he hu hy hz'.ge hd.le
  exact hd.ne' (hh ▸ hz')

namespace Mark
variable (h : Mark p)
include h

theorem all (hg : p.field.PeriodicOrbit G) : Surrounds G (vertex p) := by
  obtain ⟨z,hz,hs⟩ := encloses hg
  have hd : 0<p.field.det z := by
    obtain ⟨v,hv,hu,⟨T,hT,hp⟩,rfl⟩ := hg
    let L : Loop p.field := ⟨v,hv,hu,T,hT,hp⟩
    exact good_det (enclosed_good (show Surrounds (range L.z) z from hs) hz)
  have ha := h.toArea.pos
  rcases (axis_zero h.toArea hz).1.lt_or_gt with hy|hy
  swap
  · exact (h.toArea.same hz h.zero hy ha hd.le h.positive.le) ▸ hs
  rcases h.ne.lt_or_gt with hq|hq
  · rw [(axis_zero h.toArea hz).2.2.2.1] at hd
    exact (hd.not_ge (mul_neg_of_pos_of_neg (neg_pos.mpr hy) (h.toArea.lower_slope hq hy)).le).elim
  have hn : z≠vertex p := fun e => hy.not_ge (e.symm ▸ (show 0≤(vertex p).2 from ha.le))
  have ht := h.toArea.other_trace hz h.zero ha h.positive.le hn
  have hm : z∈p.field.marks := ⟨G,strong_orbit hg hz (horiz p) ht hs⟩
  have he := (p.flipConjugacy ha.ne').mark hm
  have hv : 0<(p.flipPoint z).2 := div_pos (neg_pos.mpr hy) ha
  have hh := (regular_nest (p.flipped_range h.range) hv).matched he
  have ha' : p.α≤p.A*(p.β-p.θ) := by rw [h.pole];exact (mul_pos ha (sub_pos.mpr h.toArea.back)).le
  exact (no_second_match ha hq h.toArea.right h.theta h.alpha ha' hh).elim

variable (hf : Hopf.first (model p) (vertex p)=0)
include hf
theorem rel : p.θ/p.β=p.f p.p := by
  have he := h.first
  rw [hf,mul_zero,eq_comm,mul_eq_zero] at he
  have he := he.resolve_left h.toArea.pos.ne'
  have ha := add_pos zero_lt_one h.toArea.pos
  have hk := h.k_pos
  have hb := h.theta.trans h.toArea.back
  unfold score at he
  unfold Params.f Params.p
  field_simp
  unfold Params.k at he ⊢
  linear_combination he

theorem strict {P : ℝ → ℝ} {r : ℝ} (hr : ReturnAt p.field G P r) : 1<deriv P r := by
  have hu := upper_orbit hr.periodic (h.all hr.periodic) h.zero h.toArea.pos
  obtain ⟨L,_,d,he⟩ := flights_of_return h.range hu hr
  rw [he,←Real.exp_zero,Real.exp_lt_exp,sub_pos]
  exact weak_equal_repels h.range (by linarith only [h.low]) h.k_pos h.pole
    (h.theta.trans h.toArea.back) h.theta (h.rel hf) (d.paired h.range)

theorem rises {m : Plane} {x : ℝ} (hc : Cross p m x) : 0<deriv (Confinement.delta p.field m) x := by
  obtain ⟨G,_,hP⟩ := hc.ray.orbit hc.zero hc.fix
  rw [delta_eq hc.ray hc.zero,sub_pos]
  exact h.strict hf hP

theorem unique 
    {m : Plane} (hy : 0<m.2) (he : p.field.eval m=0) : (p.field.nest m).encard≤1 := by
  apply (nest_hits p m).trans
  rw [encard_le_one_iff_subsingleton]
  have hpos {x y : ℝ} (hx : x∈hits p.field m) (hz : y∈hits p.field m) : ¬x<y := by
    intro hxy
    let u : Cross p m y := ⟨he,hy,hz.1,sub_eq_zero.mp hz.2⟩
    have hu := disk_return u.periodic u.surrounds he (horiz p) hz.1.pos u.launch_mem
    have hret (r : ℝ) (hr : r∈Icc x y) := hu r ⟨hx.1.pos.trans_le hr.1,hr.2⟩
    obtain ⟨r,hr,hh,hd⟩ := find_cross false (f:=Confinement.delta p.field m) hxy
      (fun t ht => ((hret t ht).regular he).1.sub analyticAt_id) ⟨hx.2.ge,hz.2.le⟩
    exact (h.rises hf ⟨he,hy,hret r hr,sub_eq_zero.mp hh⟩).not_ge hd
  exact fun _ hx _ hy => le_antisymm (le_of_not_gt (hpos hy hx)) (le_of_not_gt (hpos hx hy))


theorem simple (hc : Clear p) : Hopf.SimpleMark (model p) (vertex p) := by
  refine ⟨(evalu _ _).symm.trans h.zero,?_,(trace _ _).symm.trans h.weak,hc.1,h.toArea.infinity,hc.2,?_,?_⟩
  · rw [←field_det,model_field];exact h.positive
  · intro he
    obtain ⟨G,P,r,hr,hd⟩ := (Return.neutral_iff_return _).mp he
    rw [model_field] at hr
    exact (h.strict hf hr).ne' hd
  intro z hz _ ht
  by_contra hn
  exact h.toArea.other_trace ((evalu ..).trans hz) h.zero h.toArea.pos h.positive.le hn ((trace ..).trans ht)

end Mark
end Chambers.Ascend.Basin
