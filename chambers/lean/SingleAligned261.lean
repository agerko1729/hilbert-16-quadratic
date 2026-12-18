import SingleCoupled261
open Set
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
open Node.Elliptic (Testable direct_tags)
variable {a : Pair}
private theorem hi : (1:ℝ)^2=1 := by norm_num
private theorem hj : (-1:ℝ)^2=1 := by norm_num

theorem RailData.pure_test (h : a.RailData) (ha : angularTag (a.form 0)=1)
    (hb : 0<a.β) (hf : a.quantity<0) (ho : Absent (a.form (-a.β)) (-1,0))
    (hv : Testable (a.atMark 1 (-a.β))) : a.Pure := by
  let e := -a.β
  have ht : tr (a.form e) (1,0)=0 := by simp [rate,e]
  have hc := a.frame hi e
  have hd := a.regular_axis (e:=e) h.good hi
  have hr := rotates h.good hi le_rfl ht.ge (by rw [ht];linarith only [hd])
  have hs := h.simple e
  obtain ⟨he,hl⟩ := h.inf e
  obtain ⟨hg,hw⟩ := direct_tags hc he (by rw [direct];exact zero_lt_one)
  have hm := mark_index h.good hi e
  have hn (K) (hk : Guard (a.atMark 1 e) K) : False :=
    hv.no_wall hk (simple_push hc hs) hm ((mark_trace hi e).trans ht) (Frames.transport hc he)
      (hg.symm.trans hl) (hw.symm.trans ((a.angle_static e 0).trans ha)) (by rw [first_at];exact hf)
  refine ⟨h,ha,hb,hf,a.root hi,hd,ht,hs,he,?_,?_,?_⟩
  · apply h.ahead hi _ ho.safe
    apply Safe.pull hc
    rw [base hi]
    exact fun K hK _ => hn K (hK.guard hr hm)
  · intro z T hz
    have hG := hz.projects
    have hS := h.located hi ho.none _ hG
    have hu := FourCycles.Conjugacy.surrounds_map hc.conjugacy.map hS
    change FourCycles.Surrounds _ (act (reflect 1) (1,0)+(-1,0)) at hu
    rw [base hi] at hu
    exact hn _ (periodic_guard hr hm (hc.conjugacy.periodic hG) hu)
  intro p hp hd he
  rcases h.marks hp hd with hp|hp
  · exact hp
  rw [hp,rate] at he
  linarith only [he,hb]

theorem no_focus {f : Coeff} {n : Plane} (h : 4*det f n≤tr f n^2) : Absent f n := by
  constructor
  · intro he
    rw [Node.Focus,trace_jac,determinant_jac] at he
    exact (he.not_ge h).elim
  intro hv
  have hd := (Duplex.good hv).2
  rw [field_trace,field_det] at hd
  exact hd.not_ge h

theorem RailData.aligned (h : a.RailData) (ha : angularTag (a.form 0)=1)
    (hb : 0<a.β) (hf : a.quantity<0) (ho : 4*det (a.form (-a.β)) (-1,0)≤tr (a.form (-a.β)) (-1,0)^2)
    (hv : AlignMark.Forward (a.form (-a.β)) (-1,0)) : a.Pure := by
  apply h.pure_test ha hb hf (no_focus ho)
  let e := -a.β
  have ht : tr (a.form e) (1,0)=0 := by simp [rate,e]
  have hc := a.frame hi e
  have hd := a.regular_axis (e:=e) h.good hi
  have hr := rotates h.good hi le_rfl ht.ge (by rw [ht];linarith only [hd])
  have hm := mark_index h.good hi e
  have hf' : tr (a.atMark 1 e) 0 ^ 2<4*det (a.atMark 1 e) 0 := by
    rw [mark_trace hi,ht];linarith only [hm]
  let p := act (reflect 1) (-1,0)+(-1,0)
  exact Node.Elliptic.coupled (simple_push hc (h.simple e)) (Frames.transport hc (h.inf e).1)
    hf' (fun q hq _ => hr.rot q hq) (hv.push hc (by rw [direct];exact zero_lt_one))
    (show p≠0 by norm_num [p,act,reflect]) ((frame_zeros hc _).mpr (a.root hj))
    ((hc.eigenvalues (-1,0)).2.symm ▸ a.regular_axis h.good hj)
end Chambers.Twin.Pair