import AscendDuetValid261

/-! Persistence and capture on the passive side, even with a
    trace-zero or neutral first mark. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles Confinement One.Stable
open Bautin (model)
open Bautin.Sky (Flight)
variable {p : Params} {m a : Plane} {b : Positive.Profile}
variable {ι : Type*} {l : Filter ι} {P : ι → Params}

theorem track {v : ι → Plane} (h : Well p m)
    (ht : Tendsto (fun i=>model (P i)) l (𝓝 (model p)))
    (hv : ∀ᶠ i in l,Well (P i) (v i)) : Tendsto v l (𝓝 m) := by
  obtain ⟨g,hg⟩ := Zeros.branch_exists ((evalu p m).symm.trans h.zero) ((determinant p m).symm.trans_gt h.positive).ne'
  have ha := hg.continuous.tendsto.comp ht
  rw [hg.start] at ha
  apply ha.congr'
  filter_upwards [hv,ht.eventually hg.solves,ha.snd_nhds.eventually (Ioi_mem_nhds h.upper)] with i hi hj hk
  exact hi.unique _ hk ((evalu _ _).trans hj)

theorem Banks.hot (h : Banks p b m) (ha : p.flipped.field.eval a=0) (hy : 0<a.2) :
    0<p.flipped.field.trace a := by
  have he := (axis_zero h.region.mirror ha).2.2.1
  rw [p.flipped_R h.region.pos.ne',div_eq_zero_iff] at he
  have hk := he.resolve_right (pow_ne_zero _ h.region.pos.ne')
  have hh : -p.A*a.2< -1 := lt_of_not_ge (fun hn =>
    (h.below _ ⟨hn,mul_neg_of_neg_of_pos (neg_neg_of_pos h.region.pos) hy⟩).ne' hk)
  have hr : 1/p.A<a.2 := (div_lt_iff₀ h.region.pos).mpr (by linarith only [hh])
  rw [Params.mark_trace h.region.mirror.hp hy ha,Params.h]
  exact div_pos (mul_pos (sub_pos.mpr hr) (by linarith)) hy

theorem Cold.keep (h : Cold p b) (hc : Carry p)
    (ht : Tendsto (fun i=>model (P i).flipped) l (𝓝 (model p.flipped))) :
    ∀ᶠi in l,Carry (P i) := by
  obtain ⟨a,⟨G,hG⟩,hy⟩ := hc
  obtain ⟨w⟩ := Retention.section_exists hG.1.1
  let u := w.return_at hG.1.1
  have hd := h.strict (upper_orbit hG.1.1 hG.2.2 hG.2.1 hy) u
  have hk : 1≤(p.flipped.field.hyperbolicNest a).encard :=
    one_le_encard_iff_nonempty.mpr ⟨G,hG,_,_,u,hd.ne⟩
  obtain ⟨e⟩ := Retention.continuation ((disk_marks _).subset_good ⟨G,hG⟩)
  have hh := Retention.persists (n:=1) e hk
  have hu := Affine.physical_params.continuousAt.tendsto.comp ht
  have hv := e.continuous.snd.tendsto.comp hu
  rw [e.start] at hv
  filter_upwards [hu.eventually hh,hv.eventually (Ioi_mem_nhds hy)] with i hi hpos
  simp only [Function.comp_apply,model_field,Flow.field_coefficients] at hi
  obtain ⟨t,ht⟩ := one_le_encard_iff_nonempty.mp hi
  exact ⟨_,⟨_,ht.1⟩,hpos⟩

theorem Banks.land (h : Banks p b m) {u : Ultrafilter ι}
    (ht : Tendsto (fun i=>model (P i).flipped) (u:Filter ι) (𝓝 (model p.flipped)))
    (hh : ∀i, ∃b a,Banks (P i) b a ∧ Carry (P i))
    (hf : ¬Nonempty (Flight p.flipped)) : Carry p := by
  obtain ⟨a,ha,hy⟩ := find_zero h.region.mirror
  have hw := h.lower_well ha hy
  have hv : Still p.flipped a := ⟨hw,h.region.pure_back h.pure,hf⟩
  have hg : ∀i, ∃v r, Well (P i).flipped v ∧ Cross (P i).flipped v r := by
    intro i
    obtain ⟨b,a,h,z,⟨G,hG⟩,hz⟩ := hh i
    obtain ⟨r,hr⟩ := crossed hG.2.1 hz hG.1.1 hG.2.2
    exact ⟨z,r,h.lower_well hG.2.1 hz,hr⟩
  choose v r hv' hr using hg
  obtain ⟨x,_,hx|hx⟩ := hv.limit ht (track hw ht (Eventually.of_forall hv')) (Eventually.of_forall hr)
  · exact ((h.hot ha hy).ne' hx.2).elim
  exact ⟨a,⟨_,strong_orbit hx.periodic ha (horiz _) (h.hot ha hy).ne' hx.surrounds⟩,hy⟩

end Chambers.Ascend.Duets
