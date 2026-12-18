import SingleFree261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Branch.Mixed.Gear
variable {z : Gear}
theorem Live.find (h : z.Live) (hn : ¬z.Node) (hf : ¬z.Free) :
    ∃t,0<t ∧ (z.roll t).Free ∧ ∀s∈Icc 0 t,(z.roll s).Live := by
  have h₀ : z.r≠0 := left_ne_zero_of_mul h.dark.ne'
  rcases lt_or_gt_of_ne h₀ with hr|hr
  · have hl : z.r<2*(z.span-z.distance) := by linarith only [hr,h.larger]
    have hk : z.r+z.distance=0 := by by_contra he;exact hf ⟨hl,he⟩
    have hu : 0<2*z.m-z.r := by
      have ht := h.future hn
      unfold Gear.time d at ht
      linarith only [hk,ht]
    have ha : ∀ᶠ s in 𝓝 (0:ℝ),0<z.B+z.r*s ∧ 2*z.m*z.r<z.a-z.B+s*(z.r-s) := by
      have hc : Continuous (fun s:ℝ=>z.B+z.r*s) := by fun_prop
      have hd : Continuous (fun s:ℝ=>z.a-z.B+s*(z.r-s)) := by fun_prop
      exact (hc.continuousAt.eventually_const_lt (by simpa using h.amp)).and
        (hd.continuousAt.eventually_const_lt (by simpa using h.split))
    obtain ⟨t,ht,hh⟩ := Metric.eventually_nhds_iff.mp ha
    have hv (s) (hs : s∈Icc 0 (t/2)) : (z.roll s).Live := by
      obtain ⟨hl,hr'⟩ := hh (show Dist.dist s 0<t by rw [Real.dist_eq,sub_zero,abs_of_nonneg hs.1];exact hs.2.trans_lt (half_lt_self ht))
      exact h.roll hs.1 hl hr' (mul_pos_of_neg_of_neg (by linarith only [hr,hs.1]) (neg_of_mul_pos_right h.dark hr.le))
    have hm := hv (t/2) ⟨(half_pos ht).le,le_rfl⟩
    have hp := hm.dist2
    change (z.roll (t/2)).distance^2=z.a-2*z.m*(t/2)+(t/2)^2-(z.B+z.r*(t/2)) at hp
    refine ⟨t/2,half_pos ht,⟨?_,?_⟩,hv⟩
    · change z.r-t/2<_
      linarith only [hm.larger,hr,ht]
    intro he
    change z.r-t/2+(z.roll (t/2)).distance=0 at he
    rw [show (z.roll (t/2)).distance=t/2-z.r by linarith only [he]] at hp
    have hi := h.dist2
    rw [show z.distance= -z.r by linarith only [hk]] at hi
    linarith only [hi,hp,mul_pos hu ht]
  have hm : 0<(z.roll z.r).a-(z.roll z.r).B := by
    dsimp [Gear.roll]; linarith only [h.split]
  have hd : (z.roll z.r).distance < (z.roll z.r).span := by
    apply Real.sqrt_lt_sqrt hm.le
    dsimp [Gear.roll]
    linarith only [h.scale,h.amp,sq_nonneg z.r]
  have hc : Continuous (fun s:ℝ=>2*((z.roll s).span-(z.roll s).distance)-(z.r-s)) := by
    unfold span distance Gear.roll;fun_prop
  have hh : ∀ᶠ t in 𝓝 z.r,0<2*((z.roll t).span-(z.roll t).distance)-(z.r-t) :=
    hc.continuousAt.eventually_const_lt (by linarith only [hd])
  have ht : ∀ᶠ t in 𝓝[<] z.r,t<z.r := self_mem_nhdsWithin
  obtain ⟨t,ht,hu,hk⟩ := (ht.and (((eventually_gt_nhds hr).and hh).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t,hu,⟨sub_pos.mp hk,(add_pos (sub_pos.mpr ht) (h.move hu.le ht).dist).ne'⟩,
    fun s hs => h.move hs.1 (hs.2.trans_lt ht)⟩
end Chambers.Twin.Branch.Mixed.Gear