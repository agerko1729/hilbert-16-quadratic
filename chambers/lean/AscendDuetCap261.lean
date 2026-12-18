import AscendDuetNegative261

/-! Both nests populated and an upward crossing in one
    force a strict height bound from the oblique cofactor. -/
open Set
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles Saddle Confinement Restoration One.Stable
open Bautin (model)
open Bautin.Sky
open Bautin.Sky.Press (north)
open Fence.Port (Pair)
variable {p : Params} {m z : Plane} {x : ℝ} {b : Positive.Profile}

def Falling (p : Params) (m : Plane) := ∃x,Cross p m x ∧ deriv (Confinement.delta p.field m) x≤0
theorem falling (h : Descends p m) : Falling p m :=
  let ⟨x,hx,hd⟩ := h; ⟨x,hx,(hd x le_rfl hx).le⟩

theorem downward (t : Pair p m) : Falling p m := by
  have hu := disk_return t.right.periodic t.right.surrounds t.left.zero (horiz p)
    t.right.ray.pos t.right.launch_mem
  have hr (x : ℝ) (hx : x∈Icc t.lo t.hi) := hu x ⟨t.left.ray.pos.trans_le hx.1,hx.2⟩
  have hf : ∀ x∈Icc t.lo t.hi, AnalyticAt ℝ (Confinement.delta p.field m) x := fun x hx =>
    ((hr x hx).regular t.left.zero).1.sub analyticAt_id
  have hl : Confinement.delta p.field m t.lo=0 := sub_eq_zero.mpr t.left.fix
  have hc : Confinement.delta p.field m t.hi=0 := sub_eq_zero.mpr t.right.fix
  obtain ⟨x,hx,hzx,hdx⟩ := find_cross false t.lt hf ⟨hl.ge,hc.le⟩
  exact ⟨x,⟨t.left.zero,t.left.pos,hr x hx,sub_eq_zero.mp hzx⟩,hdx⟩

theorem bad_rise (w : LargerSide p) (h : Falling p m) (hy : ∀y,m.2<y → p.R y<0)
    (hf : ∀ y,0<y → 0≤res p (north p) y) : False := by
  obtain ⟨x,v,ht⟩ := h
  obtain ⟨G,hg,hr⟩ := v.ray.orbit v.zero v.fix
  have he : launch m x∈G∩markRay m := hg.symm ▸ mem_singleton _
  have hv := periodic_inside hr.periodic (enclosed_good v.surrounds v.zero) (horiz p) he.1
  have hu := upper_orbit hr.periodic hv v.zero v.pos
  rw [delta_eq v.ray v.zero] at ht
  exact (board_excludes w hu hv hr v.pos v.zero hy (north_facts w).2.1 hf).not_ge (sub_nonpos.mp ht)

theorem linear (w : LargerSide p) (y : ℝ) :
    res p (north p) y=railB p (north p)*y+res p (north p) 0 := by
  rw [res_expand,(north_facts w).1,zero_mul,zero_add]

theorem dual_limit (w : Well p m) (hM : Falling p m ∨ p.field.trace m≤0)
    (hn : Falling p.flipped z) (hz : ∀y,z.2<y → p.flipped.R y<0) :
    res p (north p) 0<0 := by
  by_contra! ht
  have hg : 0<railB p (north p) := by
    by_contra! he
    apply bad_rise w.region.mirror hn hz
    intro y hy
    rw [linear w.region.mirror,Press.north_flip,(dual_rail w.region _).1,(dual_rail w.region _).2]
    exact add_nonneg (mul_nonneg (div_nonneg (neg_nonneg.mpr he) w.region.pos.le) hy.le) (div_nonneg ht (sq_nonneg _))
  have hf (y : ℝ) (hy : 0<y) : 0<res p (north p) y := by
    rw [linear w.region]
    exact add_pos_of_pos_of_nonneg (mul_pos hg hy) ht
  have hb (y : ℝ) (hy : m.2<y) : p.R y<0 := (w.sign_R (w.upper.trans hy)).2.mpr hy
  rcases hM with hh|hh
  · exact bad_rise w.region hh hb (fun y hy => (hf y hy).le)
  obtain ⟨_,hg,hs⟩ := north_facts w.region
  have he := board_mark w.region w.upper w.zero hs hb (fun y hy => (hf y hy).le)
  have hq := w.region.left
  have ha := mul_nonpos_of_nonneg_of_nonpos (show 0≤share p by unfold share;positivity) hh
  have h₁ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha.trans (mul_pos hg w.upper).le)) he
  have h₂ := mul_pos w.upper (hf _ w.upper)
  have h₃ := cofactor w.region (north p) m
  rw [w.zero] at h₃
  simp only [Prod.snd_zero,Prod.fst_zero,mul_zero,sub_self] at h₃
  linarith only [h₁,h₂,h₃]

def Ceiling (p : Params) (b : Positive.Profile) := B p * b.ρ * b.S < p.A * J p
theorem ceiling (w : LargerSide p) (hb : Positive.Represents p b) (hf : res p (north p) 0<0) : Ceiling p b := by
  rw [←eq_one w,(horizontal w hb 1).1,mul_one] at hf
  exact sub_neg.mp (neg_of_mul_neg_right hf (bounds w).2.2.2.2.le)
theorem Cold.ceiling (h : Cold p b) (w : Well p m) (ht : p.field.trace m≤0)
    (hm : z∈p.flipped.field.marks) (hy : 0<z.2) : Ceiling p b :=
  Duets.ceiling w.region h.repr (dual_limit w (.inr ht) (falling (h.back_descends hm hy)) (fun _ => h.beyond hm hy))

theorem Data.bound (h : Data (3,2) p m) (hb : Positive.Represents p b) : Ceiling p b := by
  obtain ⟨z,hm,hy⟩ := h.back
  have ht : p.field.trace m≠0 := by
    rw [trace]
    apply Affine.occupied_trace h.live
    change m∈(field (model p)).marks
    rw [model_field];exact h.mark
  rcases lt_or_gt_of_ne ht with ht|ht
  · have hs := h.asCold ht hb
    exact hs.ceiling (hs.upper (h.cold hb ht) h.mark h.high) ht.le hm hy
  obtain ⟨s,he⟩ := h.source ht hb
  rw [Params.mark_trace h.toLargerSide.hp h.high h.zero,Params.h,div_pos_iff_of_pos_right h.high] at ht
  have ha := sub_pos.mp (pos_of_mul_pos_left ht (by linarith [h.high]))
  have w := s.upper_well h.toLargerSide he h.zero ha.le
  have v := s.lower_well h.toLargerSide he ((disk_marks _).subset_good hm).1 hy
  exact ceiling h.toLargerSide hb (dual_limit w (.inl (downward h.pair.some))
    (falling (s.back_descends hm hy)) (fun _ hp => (v.sign_R (hy.trans hp)).2.mpr hp))

end Chambers.Ascend.Duets
