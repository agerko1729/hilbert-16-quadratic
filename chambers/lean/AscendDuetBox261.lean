import AscendDuetModel261
import AscendFullStack261

/-! Simultaneous matches give opposite corrected roots.  A second
    orbit in the first nest forces a strict secondary residue. -/
open Set
noncomputable section
namespace Chambers.Ascend.Duets
open Chambers.Affine
open Bautin (model)
open FourCycles Saddle Confinement Restoration One.Stable
open Fence.Port (Pair)
variable {p : Params} {m : Plane} {n : ℕ∞ × ℕ∞} {b : Positive.Profile}

theorem Data.zero (h : Data n p m) : p.field.eval m=0 := ((disk_marks _).subset_good h.mark).1

theorem Data.pair (h : Data (3,2) p m) : Nonempty (Pair p m) := by
  apply Fence.Port.pair h.zero h.high
  rw [←model_field]
  exact (congrArg Prod.snd h.size).ge

theorem Data.profile (h : Data n p m) : ∃b,Positive.Represents p b := by
  obtain ⟨x,hx⟩ := h.mark
  obtain ⟨z,⟨y,hy⟩,hz⟩ := h.back
  obtain ⟨v⟩ := (Positive.Side.of_regular (regular_nest h.toLargerSide.hp h.high)).flight x hx
  obtain ⟨w⟩ := (Positive.Side.of_regular (regular_nest (p.flipped_range h.toLargerSide.hp) hz)).flight y hy
  obtain ⟨r,hr,he⟩ := v.root h.left h.right h.pos
  obtain ⟨s,hs,hf⟩ := w.root h.left h.right (one_div_pos.mpr h.pos)
  rw [Positive.correction_flip p h.pos,div_eq_zero_iff,neg_mul] at hf
  exact Positive.represents_of_roots p h.left h.right h.pos h.theta.le (fun e => (h.theta.ne e).elim)
    hr (mul_pos h.pos hs) he (hf.resolve_right (pow_ne_zero _ h.pos.ne'))

theorem Data.warm (h : Data n p m) (hb : Positive.Represents p b) (ht : 0<p.field.trace m) :
    0<b.d := by
  rcases Params.sign_of_upper_mark h.toLargerSide.hp h.high h.mark with ha|ha|ha
  · exact (ht.not_gt ha.1).elim
  · exact (ht.ne' ha.1).elim
  have hs := mul_neg_of_pos_of_neg (add_pos zero_lt_one h.pos) ha.2
  rw [hb.shift_eq] at hs
  exact pos_of_mul_neg_right (neg_of_mul_neg_left hs (add_pos h.pos b.S_pos).le) (neg_nonpos.mpr b.u_pos.le)

theorem Data.cold (h : Data n p m) (hb : Positive.Represents p b) (ht : p.field.trace m<0) :
    b.d<0 := by
  rcases Params.sign_of_upper_mark h.toLargerSide.hp h.high h.mark with ha|ha|ha
  · have hs := mul_pos (add_pos zero_lt_one h.pos) ha.2
    rw [hb.shift_eq] at hs
    exact neg_of_mul_pos_right (pos_of_mul_pos_left hs (add_pos h.pos b.S_pos).le) (neg_nonpos.mpr b.u_pos.le)
  · exact (ht.ne ha.1).elim
  exact (ht.not_gt ha.1).elim

theorem upwards (t : Pair p m) :
    ∃ G P r, G⊆upperHalfPlane ∧ Surrounds G m ∧ ReturnAt p.field G P r ∧ 1≤deriv P r := by
  have hu := disk_return t.right.periodic t.right.surrounds t.left.zero (horiz p)
    t.right.ray.pos t.right.launch_mem
  have hr (x : ℝ) (hx : x∈Icc t.lo t.hi) := hu x ⟨t.left.ray.pos.trans_le hx.1,hx.2⟩
  have hf : ∀ x∈Icc t.lo t.hi, AnalyticAt ℝ (Confinement.delta p.field m) x := fun x hx =>
    ((hr x hx).regular t.left.zero).1.sub analyticAt_id
  have hl : Confinement.delta p.field m t.lo=0 := sub_eq_zero.mpr t.left.fix
  have hc : Confinement.delta p.field m t.hi=0 := sub_eq_zero.mpr t.right.fix
  obtain ⟨x,hx,hzx,hdx⟩ := find_cross true t.lt hf ⟨hl.le,hc.ge⟩
  exact middle ⟨t.left.zero,t.left.pos,hr x hx,sub_eq_zero.mp hzx⟩ hdx

theorem Data.source (h : Data (3,2) p m) (ht : 0<p.field.trace m) (hb : Positive.Represents p b) :
    FullBox p b ∧ Short p := by
  have hd := h.warm hb ht
  obtain ⟨G,P,r,hG,hm,hP,hn⟩ := upwards h.pair.some
  obtain ⟨hs,_,hv⟩ := ChamberInputs.positive_source_domain h.toLargerSide.hp hb hd hG hP hn
  have hr : p.A≤b.ρ := by unfold Positive.Profile.d at hd;rw [hb.A] at hd;linarith
  have hf : FullBox p b := by
    refine ⟨hb,hr,by rw [←One.cutoff_eq hb];exact hs.le,?_⟩
    rcases hv with hv|⟨h₁,_,h₂,h₃⟩
    · exact .inl (Box.of_domain hb hd hv)
    exact .inr ⟨h₁,h₂.le,h₃.le⟩
  rw [Params.mark_trace h.toLargerSide.hp h.high h.zero,Params.h,div_pos_iff_of_pos_right h.high] at ht
  have ha := sub_pos.mp (pos_of_mul_pos_left ht (by linarith [h.high]))
  exact ⟨hf,fun _ hy => hf.projection hG hP hn h.zero ha.le hm hy⟩

end Chambers.Ascend.Duets
