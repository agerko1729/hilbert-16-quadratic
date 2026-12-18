import AxisThree261
import GlideImage261

/-! In an aligned configuration a directed network stays
on the side of the invariant line containing its pivot.
Even a horizontal saddle at infinity is missed. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.AxisThree.Data
open Chambers.Affine Chart Wheel
variable (z : Data) {d : ℝ} {N : Network (z.F d)} {p : Space}

def Y (v : Space) := v.1.2
def rate (d : ℝ) (v : Space) := v.1.1-radial (z.F d) v

theorem knot (h : z.Good) (hp : p ∈ N.knots) (hy : Y p = 0) : p.2 = 0 ∧ p.1.1^2=1 := by
  have hs := N.isSaddle hp
  change p.1.2=0 at hy
  rcases hs.2.2 with hd|hd
  · have he := (z.axis h (finite_zero hd.1.ne' hs.2.1).2 (by simp [affine,hy])).1
    exact (hd.2.not_gt he).elim
  exact ⟨hd.1,by simpa [hy,hd.1] using hs.1.1⟩

theorem invariant (h : z.Good) : N.Invariant Y (z.rate d) := by
  have hc : Continuous (z.rate d) := by unfold rate radial hom; fun_prop
  refine ⟨fun _ _ => (continuous_snd.comp continuous_fst).continuousAt,fun _ _ => hc.continuousAt,
    fun _ _ _ e => hc.comp e.orbit.cont,?_,?_⟩
  · intro a b w e t
    refine (e.orbit.Y t).congr_deriv ?_
    simp [Y,rate,compact,F,Chart.rect,hom]; ring
  intro p hp hy
  obtain ⟨hw,hx⟩ := z.knot h hp hy
  change p.1.2=0 at hy
  have he : z.rate d p = p.1.1*(1-z.k) := by simp [rate,F,Chart.rect,radial,hom,hy,hw,hx]; ring
  rw [he]
  exact mul_ne_zero (by intro he; simp [he] at hx) (sub_ne_zero.mpr h.2.2.2.2.1.symm)

theorem noaxis (h : z.Good) (hh : N.Pivot z.mark) {a b : Space} {w : ℝ → Space}
    (e : N.Track a b w) (hy : ∀ t, Y (w t)=0) : False := by
  let X := fun p : Space => p.1.1
  have hc : Continuous X := continuous_fst.comp continuous_fst
  have hY : Continuous Y := continuous_snd.comp continuous_fst
  have hzero : Y ∘ w = fun _ => 0 := funext hy
  have ha : Y a = 0 := tendsto_nhds_unique ((hY.tendsto _).comp e.start) (by rw [hzero]; exact tendsto_const_nhds)
  have hb : Y b = 0 := tendsto_nhds_unique ((hY.tendsto _).comp e.stop) (by rw [hzero]; exact tendsto_const_nhds)
  have h₁ : X a ^ 2 = 1 := (z.knot h e.left ha).2
  have h₂ : X b ^ 2 = 1 := (z.knot h e.right hb).2
  have hv (t : ℝ) : 0 < (w t).2 ∧ 0 < (hom (z.F d) (w t).1 (w t).2).1 := by
    have he := hh.angular e t
    have ht : (w t).1.2=0 := hy t
    have hs : Network.sense (z.F d) z.mark = z.s := by simp [Network.sense,F,Chart.rect,jac,mark]
    have hq : (hom (z.F d) (w t).1 (w t).2).2=0 := by simp [hom,F,Chart.rect,ht]
    rw [hs] at he
    unfold wedge Sense.vector at he
    rw [hq] at he
    simp only [Prod.snd_sub,Prod.smul_snd,smul_eq_mul,mark,ht,mul_zero,zero_sub] at he
    have he' : 0 < z.s^2*((w t).2*(hom (z.F d) (w t).1 (w t).2).1) := by linarith only [he]
    have hv := pos_of_mul_pos_right he' (sq_nonneg _)
    have hw := (e.orbit.mem t).2
    exact ⟨hw.lt_of_ne' (left_ne_zero_of_mul hv.ne'),pos_of_mul_pos_right hv hw⟩
  have hm : StrictMono (X ∘ w) := by
    apply strictMono_of_deriv_pos
    intro t
    have he : (w t).1.2=0 := hy t
    have hu := (e.orbit.mem t).1
    rw [he] at hu
    change 0 < deriv (fun t => (w t).1.1) t
    rw [(e.orbit.X t).deriv,show (compact (z.F d) (w t)).1.1 =
      (w t).2^2*(hom (z.F d) (w t).1 (w t).2).1 by
        unfold compact radial; rw [he]
        linear_combination -(hom (z.F d) (w t).1 (w t).2).1*hu]
    exact mul_pos (sq_pos_of_pos (hv t).1) (hv t).2
  have ha' := (hc.tendsto _).comp e.start
  have hb' := (hc.tendsto _).comp e.stop
  have he := ends_lt hm ha' hb'
  have hs : X a < 0 ∧ 0 < X b := by
    rcases sq_eq_one_iff.mp h₁ with h₁|h₁ <;> rcases sq_eq_one_iff.mp h₂ with h₂|h₂ <;>
      constructor <;> linarith only [he,h₁,h₂]
  obtain ⟨s,hs'⟩ := (ha'.eventually (eventually_lt_nhds hs.1)).exists
  obtain ⟨t,ht,ht'⟩ := ((eventually_ge_atTop s).and (hb'.eventually (eventually_gt_nhds hs.2))).exists
  obtain ⟨u,_,hu⟩ := intermediate_value_Icc ht (hc.comp e.orbit.cont).continuousOn ⟨hs'.le,ht'.le⟩
  change (w u).1.1 = 0 at hu
  have he := (hv u).2
  have hv : (w u).1.2 = 0 := hy u
  simp [hom,hu,hv,F,Chart.rect] at he
  linarith only [he,mul_nonneg h.2.1.le (sq_nonneg (w u).2)]

theorem correct_side (h : z.Good) (hh : N.Pivot z.mark) (hp : p ∈ N.support) : 0 < p.1.2/z.s := by
  have hs := (z.invariant h).sided fun _ _ _ e => z.noaxis h hh e
  obtain ⟨a,ha⟩ := N.inhabit
  obtain ⟨S,hS⟩ := spherical_tracks (N.go a ha a ha)
  obtain ⟨q,hq,t,_,he⟩ := hS.ray hh (show ((1,0):Plane) ≠ 0 by simp)
  have hy : Y q = q.2*z.s := by
    have hv := congrArg Prod.snd he
    simp [Sense.vector,mark] at hv
    unfold Y; linarith only [hv]
  have hw := (N.disk_mem (hS.sub hq)).2
  rcases hs with hs|hs
  · exact div_pos (hs _ hp) (pos_of_mul_pos_right (hy ▸ hs _ (hS.sub hq)) hw)
  exact div_pos_of_neg_of_neg (hs _ hp) (neg_of_mul_neg_right (hy ▸ hs _ (hS.sub hq)) hw)

end Chambers.AxisThree.Data