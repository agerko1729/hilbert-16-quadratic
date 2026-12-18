import TiltThird261
import GlideAlign261

/-! A mixed triple either reaches a secant alignment or
both sources lie to the left of the unique sink. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.AlignTrio
open Chambers.Affine Chart Wheel
variable {f g : Coeff} {p q r : Plane}

def Leftward (f : Coeff) :=
  Form f ∧ f 6 ≠ 0 ∧ 1 < f 3 ∧ ∃ p q r, Correct f p r ∧ Correct f q r ∧ p.1 < q.1 ∧ q.1 < 0 ∧ 0 < r.1

theorem closer (hf : f ∈ U) (ho : NoOrbit f) (hp : Correct f p r) (hq : Correct f q r)
    (ha : Tilt.Secant f p r) (hb : Tilt.Secant f q r) (hs : r.1 < p.1) (ht : r.1 < q.1)
    (hmark : ∀ z ∈ marks f, z = p ∨ z = q ∨ z = r)
    (he : ∃ a ≥ (1:ℝ), a*Tilt.short f p r = Tilt.short f q r) : Reached f := by
  have hv := ha.target hs hp (t:=Tilt.short f p r) ⟨1,le_rfl,one_mul _⟩
  have hw := hb.target ht hq he
  refine ⟨_,p,r,Tilt.targeted hf ho ha.form ?_,ha.matched hs⟩
  intro z hz
  rcases hmark z hz with rfl|rfl|rfl
  · exact hv.1
  · exact hw.1
  exact hv.2

private theorem order_rays {a b : ℝ} (h : 0 < a*b) :
    (∃ r ≥ (1:ℝ), r*a=b) ∨ (∃ r ≥ (1:ℝ), r*b=a) := by
  have ha := left_ne_zero_of_mul h.ne'
  have hb := right_ne_zero_of_mul h.ne'
  have hc : 0 < a/b := div_pos_iff.mpr (mul_pos_iff.mp h)
  rcases le_total 1 (a/b) with he|he
  · exact .inr ⟨a/b,he,div_mul_cancel₀ _ hb⟩
  exact .inl ⟨(a/b)⁻¹,(one_le_inv₀ hc).mpr he,by field_simp⟩

theorem split_rect (hf : f ∈ U) (ho : NoOrbit f) (hc : Form f) (hk : 1 < f 3) (h₆ : f 6 ≠ 0)
    (hp : Correct f p r) (hq : Correct f q r) (hx : p.1 < q.1)
    (hmark : ∀ z ∈ marks f, z = p ∨ z = q ∨ z = r) : Reached f ∨ Leftward f := by
  have ha := Tilt.Secant.correct hc h₆ hp
  have hb := Tilt.Secant.correct hc h₆ hq
  rcases lt_or_gt_of_ne hb.nx with ht|ht
  swap
  · obtain ⟨h1,h2,_⟩ := hb.reverse ht hq
    exact .inr ⟨hc,h₆,hk,p,q,r,hp,hq,hx,h1,h2⟩
  left
  rcases lt_or_gt_of_ne ha.nx with hs|hs
  swap
  · exact boost hf ho hc.infty.2 hq hp (Tilt.opposite hb ha hk hp hs ht)
  rcases lt_trichotomy (ang f (r-p)*ang f (r-q)) 0 with he|he|he
  · exact boost hf ho hc.infty.2 hp hq he
  · rcases mul_eq_zero.mp he with he|he
    · exact ⟨_,_,_,JoinedIn.refl hf,hp,he⟩
    exact ⟨_,_,_,JoinedIn.refl hf,hq,he⟩
  have hh : 0 < Tilt.short f p r*Tilt.short f q r := by
    rw [ha.original,hb.original,mul_mul_mul_comm,mul_mul_mul_comm (Tilt.short f p r)] at he
    exact pos_of_mul_pos_left
      (pos_of_mul_pos_left he (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mul_pos_of_neg_of_neg (sub_neg.mpr hs) (sub_neg.mpr ht)).le
  rcases order_rays hh with hv|hv
  · exact closer hf ho hp hq ha hb hs ht hmark hv
  exact closer hf ho hq hp hb ha ht hs (fun z hz => or_left_comm.mp (hmark z hz)) hv

theorem rect_cases (hf : f ∈ U) (ho : NoOrbit f) (hc : Form f) (hr : profile f = (3,1,2,1))
    (h₆ : f 6 ≠ 0) : Reached f ∨ Leftward f := by
  have hi := (Zeros.profile_index hf).2
  simp only [profile,Zeros.counts,Prod.mk.injEq] at hr
  have hk : 1 < f 3 := by rcases hc.tags with h|h; omega; exact h.1
  obtain ⟨p,q,hne,hP⟩ := ncard_eq_two.mp hr.2.2.1
  obtain ⟨r,hN⟩ := ncard_eq_one.mp hr.2.2.2
  have hp : Correct f p r := ⟨by simp [hP],by simp [hN]⟩
  have hq : Correct f q r := ⟨by simp [hP],hp.2⟩
  have hm (z : Plane) (hz : z ∈ marks f) : z = p ∨ z = q ∨ z = r := by
    rcases lt_or_gt_of_ne (trace_ne_zero hf _ hz.1 hz.2) with ht|ht
    · have he : z ∈ Zeros.sinks f := ⟨hz.1,hz.2,ht⟩
      exact .inr (.inr (by simpa [hN] using he))
    have he : z ∈ Zeros.sources f := ⟨hz.1,hz.2,ht⟩
    rw [hP] at he
    exact he.imp_right Or.inl
  have ht := Tilt.Secant.make hc h₆ ⟨hq.1.1,hq.1.2.1⟩ ⟨hp.1.1,hp.1.2.1⟩ hne
  rcases lt_or_gt_of_ne ht.nx with hx|hx
  · exact split_rect hf ho hc hk h₆ hp hq hx hm
  exact split_rect hf ho hc hk h₆ hq hp hx fun z hz => or_left_comm.mp (hm z hz)

theorem split (hf : f ∈ U) (ho : NoOrbit f) (hr : profile f = (3,1,2,1)) :
    Reached f ∨ ∃ g, JoinedIn U f g ∧ Leftward g := by
  have hi := (Zeros.profile_index hf).2
  have ha : angularTag f = 3 := congrArg Prod.fst hr
  have hl : leadingTag f ≠ -2 := by
    simp only [profile,Zeros.counts,Prod.mk.injEq] at hr
    omega
  let g := transform f
  obtain ⟨_,_,_,_,hj⟩ := Chart.normalize hf ha hl
  have hc : Form g := form hf ha hl
  have hh : ∃ k, JoinedIn U f k ∧ Form k ∧ k 6 ≠ 0 := by
    by_cases hz : g 6 = 0
    swap
    · exact ⟨_,hj,hc,hz⟩
    have he : Tendsto (Duet.Hyper.lift g) (𝓝[>] 0) (𝓝 g) := by
      have hv := (Duet.Hyper.lift_cont g).tendsto (g 6)
      rw [Duet.Hyper.lift_id hc.1,hz] at hv
      exact hv.mono_left nhdsWithin_le_nhds
    obtain ⟨a,ha,hv⟩ := (eventually_mem_nhdsWithin.and (he.eventually (Duet.Hyper.near_join hj.target_mem))).exists
    exact ⟨_,hj.trans hv,Duet.Hyper.lift_form hc a,(show 0<a from ha).ne'⟩
  obtain ⟨k,hj,hk,hn⟩ := hh
  rcases rect_cases hj.target_mem (Duet.Hyper.vacancy hj ho) hk ((Duet.joined_profile hj).symm.trans hr) hn with he|he
  · exact .inl (he.transport hj)
  exact .inr ⟨_,hj,he⟩

end Chambers.AlignTrio
