import AscendRoofOther261
import AscendRoofCycle261

/-! In the three-cycle single-nest case there is no
strict inward comparison graph in the opposite chart. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Confinement
open Bautin (model)
open Bautin.Sky (Roof)
variable {p : Params} {m : Plane}

theorem Well.roof_mark (h : Well p m) (ht : 0<p.field.trace m) (u : Roof p)
    (hf : (Limit.fixed (model p)).Finite) : 0<u.span m := by
  obtain ⟨x,hx⟩ := exists_lt (min 0 (h.roof u))
  obtain ⟨z,hz₀,hz⟩ := Solution.complete (model p) (Lift.up_disk (launch m x))
  have h₀ : affine (z 0)=launch m x := by rw [hz₀,Lift.affine_up]
  have hw : 0<(z 0).2 := by rw [hz₀];exact Wheel.up_pos _
  have hv : compact (model p) (z 0)≠0 := by
    intro he
    have hh := congrArg Prod.snd (finite_zero hw.ne' he).2
    rw [h₀,←evalu,h.launch_rate] at hh
    exact (mul_neg_of_neg_of_pos (hx.trans_le (min_le_left _ _)) h.upper).ne hh
  have hz := hz.trajectory hv
  have hs := h.roof_stay hz hw u (hx.le.trans (min_le_right _ _)) h₀
  obtain ⟨t,ht,h₁,h₂⟩ := h.later ht u hf hz hw ((eventually_gt_atTop 0).mono hs) 0
  have he := launch_at h₂
  have hu := (h.roof_at u _).mp (he.symm ▸ (hs _ ht).2)
  have hm := (h.roof_at u 0).mpr ((sub_pos.mpr h₁).trans hu)
  rw [show launch m 0=m by simp [launch]] at hm
  exact hm.2

theorem Stack.no_other (s : Stack p m) (hp : LargerSide p) (hc : p.field.cycles.encard=3)
    {z : Plane} (hm : z∈p.flipped.field.marks) (hy : 0<z.2) : False := by
  have hn := (p.flipped.flipConjugacy hp.mirror.pos.ne').mark hm
  change p.flipped.flipPoint z∈p.flipped.flipped.field.marks at hn
  rw [p.flipped_flipped hp.pos.ne'] at hn
  have hv : (p.flipped.flipPoint z).2<0 := div_neg_of_neg_of_pos (neg_neg_of_pos hy) hp.mirror.pos
  obtain ⟨G,hG⟩ := hn
  have he : G∉p.field.nest m := by
    intro h
    obtain ⟨a,_,_,hh⟩ := periodic_orbit_mark h.1.1
    rw [hh _ hG.2.1 hG.2.2,←hh _ h.2.1 h.2.2] at hv
    exact s.low.pos.not_gt hv
  have hr : insert G (p.field.nest m)⊆p.field.cycles :=
    insert_subset hG.1 (fun _ hh => hh.1)
  have hh := encard_mono hr
  rw [encard_insert_of_notMem he,hc] at hh
  have h₄ := (add_le_add_left s.count 1).trans hh
  norm_num at h₄

theorem Stack.no_back_roof (s : Stack p m) (hp : LargerSide p) (hb : 0≤p.β)
    (hc : p.field.cycles.encard=3) : ¬Nonempty (Roof p.flipped) := by
  rintro ⟨u⟩
  obtain ⟨r,hr⟩ := s.full_box hp hb
  obtain ⟨a,ha,ht⟩ := hr.lower_source hp (s.full_short hp hb hr)
  have hf := hp.mirror.finite_fixed (hp.pure_back (s.larger_pure hp hb))
  obtain ⟨x,hx⟩ := ha.roof_cycle ht u hf (ha.roof_mark ht u hf)
  exact s.no_other hp hc ⟨_,strong_orbit hx.periodic hx.zero (horiz _) ht.ne' hx.surrounds⟩ hx.pos

end Chambers.Ascend