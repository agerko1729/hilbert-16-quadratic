import BinestPath261
import BinestExtract261
import Expansion261

/-! Restore the side of the original rectangular chart.
For a marked clockwise source, the remaining reflection
is determined by the signs of q and 1+2q. -/
open Set
noncomputable section
namespace Chambers.Binest
open Chambers.Affine Wheel
open Chart.Pair (wrap unscale push_wrap)
variable {s : ℝ} {f : Coeff}

theorem twins_source (h : f ∈ sourceFields s unequalCounts) : Twins f := by
  by_contra hn
  have he : (field f).cycles = (field f).nest 0 := by
    apply Subset.antisymm _ (fun _ hz => hz.1)
    intro G hG
    obtain ⟨p,hp,hz⟩ := (FourCycles.disk_marks _).cover hG
    have hu : p=0 := by by_contra ha;exact hn ⟨p,0,hp,h.2.2.2.2.1,ha⟩
    rwa [hu] at hz
  exact h.2.2.2.2.2 (congrArg Set.encard he)

theorem sign_shape (h : Chart.Rect f) (hs : Shape f) (hf : f ∈ U) :
    sigma f = 1 ↔ f 3 < 0 := by
  have ha := sigma_disc hf h.2.2.1
  have hh : disc f = (f 4)^2+4*(1-f 3)*f 5 := by simp [disc,beta,kappa,h.2.2.2.1,h.2.2.2.2]
  rcases hs with he|he
  · have hu : disc f < 0 := hh.symm ▸ he.2
    rw [abs_of_neg hu] at ha
    exact iff_of_true ((mul_eq_right₀ (neg_ne_zero.mpr hu.ne)).mp ha) he.1
  have hu : 0 < disc f := by
    rw [hh]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (mul_pos (by norm_num) (sub_pos.mpr he.2.1)) he.2.2)
  exact iff_of_false (fun ht => by rw [ht,one_mul,abs_of_pos hu] at ha;linarith only [ha,hu]) he.1.not_gt

theorem shape_wrap (h : Shape f) (hn : f 6 ≠ 0) : Shape (wrap f) := by
  rcases h with ha|ha
  · left
    refine ⟨ha.1,?_⟩
    change (f 4*f 6)^2+4*(1-f 3)*(f 5*(f 6)^2)<0
    have hh : (f 4)^2+4*(1-f 3)*f 5<0 := ha.2
    linarith only [mul_neg_of_neg_of_pos hh (sq_pos_of_ne_zero hn)]
  exact .inr ⟨ha.1,ha.2.1,mul_pos ha.2.2 (sq_pos_of_ne_zero hn)⟩

theorem occ_present {p : Plane} (h : occupied f p) : Tests.Present (field f) p := by
  obtain ⟨G,hG⟩ := h
  exact .inr ⟨G,hG.1.1,hG.2.2⟩

namespace Data
def placed (w : Data) (t : ℝ) : Coeff := if 0 < w.slope then reflect (w.F t) else w.F t

theorem Band.locate {w : Data} {t : ℝ} (h : w.Band t) {p : Plane}
    (hz : vel (w.F t) p=0) (hd : 0<det (w.F t) p) (ht : 0<tr (w.F t) p) :
    0<w.slope*p.2 := by
  obtain ⟨a,b⟩ := w.sides h.valid.roots
  rcases w.marks h.valid.roots hz hd with rfl|rfl
  · have ha := nonneg_of_mul_nonneg_left h.traces.1 ht
    exact mul_pos (lt_of_le_of_ne ha h.valid.slope_ne.symm) a
  have ha := neg_nonneg.mp (nonneg_of_mul_nonneg_left h.traces.2 ht)
  exact mul_pos_of_neg_of_neg (lt_of_le_of_ne ha h.valid.slope_ne) b

theorem Band.place {w : Data} {t : ℝ} (h : w.Band t) (hf : f ∈ U) (hr : Chart.Rect f)
    (hm : Pushes (unscale f) 0 (w.F t) f)
    {p : Plane} (hp : occupied f p) (ht : 0<tr f p) (hc : CW f p) :
    JoinedIn U f (w.placed t) := by
  have hu : p.2<0 := by
    simpa [wedge,act,jac,hr.1,hr.2.2.1,hr.2.2.2.1] using hc (1,0) (by simp)
  obtain ⟨v,rfl⟩ := surj_frame hm p
  have hz := (frame_zeros hm v).mp (occupied_focus hp).1
  have hd := det_pos hp
  rw [(hm.eigenvalues v).1] at ht
  rw [(hm.eigenvalues v).2] at hd
  have hh := h.locate hz hd ht
  have he : determinant (unscale f)*v.2<0 := by simpa [unscale,act,determinant,wedge,mul_comm] using hu
  have hw := hm.regular.mp hf
  rcases mul_pos_iff.mp hh with hh|hh
  · rw [placed,ite_eq_left hh.1]
    have hj := (mirror_push (reflect (w.F t)))
    rw [reflect_twice] at hj
    apply ((hj.comp hm).joined _ ((reflect_U _).mpr hw)).symm
    rw [det_comp]
    exact mul_pos_of_neg_of_neg (neg_of_mul_neg_left he hh.2.le) (by norm_num [mirror2,determinant,wedge])
  rw [placed,ite_eq_right hh.1.not_gt]
  exact (hm.joined (pos_of_mul_neg_left he hh.2.le) hw).symm
end Data

structure Charted (f : Coeff) (w : Binest.Data) (t : ℝ) : Prop where
  band : w.Band t
  regular : w.F t ∈ U
  sign : sigma f=1 ↔ w.q<0
  joined : JoinedIn U f (w.placed t)

theorem charted (h : f ∈ sourceFields s unequalCounts) (hl : leadingTag f=0) :
    ∃ w t, Charted f w t := by
  obtain ⟨M,u,g,hm,hM,hr,hs,hj⟩ := align (twins_source h) h.1 hl
  have htw := (twins_source h).push hM
  have hn := right_ne_zero_of_mul (N_pos htw hj.target_mem hr).ne'
  have hp := push_wrap hr hn
  have hw := hp.regular.mp hj.target_mem
  obtain ⟨w,t,he,hh,ha,hb⟩ := extract (htw.push hp.inverse) hw (by simp [wrap,Chart.Rect,Chart.rect])
    (shape_wrap hs hn) rfl
  have hc : w.Band t := ⟨he,occ_present ha,occ_present hb⟩
  have hq : g 3=w.q := congrArg (fun y : Coeff => y 3) hh
  rw [hh] at hp hw
  refine ⟨w,t,hc,hw,?_,hj.trans (hc.place hj.target_mem hr hp (moves hM h.2.2.2.2.1) ?_
    (hM.rotation hm h.2.2.2.1))⟩
  · rw [sigma_joined hj,sign_shape hr hs hj.target_mem,hq]
  rw [(hM.eigenvalues _).1,h.2.2.1.2];exact zero_lt_one
end Chambers.Binest
