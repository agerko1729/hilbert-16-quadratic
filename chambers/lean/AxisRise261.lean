import AxisSide261
import FanInside261

/-! A small auxiliary shear makes comparison at the moving
saddle directions strict when the off-axis trace is raised. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.AxisThree.Data
open Chambers.Affine Chart Wheel
variable (z : Data) {d t : ℝ} {p : Plane} {K : Set Plane}

private theorem tilt_join {f : Coeff} (hf : f ∈ U) (ht : 0 < tr f 0) :
    ∃ s < (0:ℝ), JoinedIn U f (Tilt.move f s) ∧ 0 < tr (Tilt.move f s) 0 := by
  have he : Tendsto (Tilt.move f) (𝓝[<] 0) (𝓝 f) := by
    have he := (Tilt.cont f).tendsto 0
    rw [Tilt.stationary] at he
    exact he.mono_left nhdsWithin_le_nhds
  have hc : Continuous (fun f : Coeff => tr f 0) := by unfold tr; fun_prop
  exact (eventually_mem_nhdsWithin.and (he.eventually ((Duet.Hyper.near_join hf).and
    (continuousAt_const.eventually_lt hc.continuousAt ht)))).exists

theorem network (h : z.Good) (hd : 0 < d+z.b) (ht : d < t)
    (hu : z.F d ∈ U) (hn : NoOrbit (z.F d)) (N : Network (z.F t)) : False := by
  have hi := (z.infty h t).1
  have he : 0 < t+z.b := by linarith only [hd,ht]
  have hfin := z.finite h he
  have hh := N.pivot_of_one hi (fun p hp hj => hfin ⟨p,hp,.inl hj⟩) (fun p hp hd => z.only h hp hd)
  let f := z.turn d
  let g := z.turn t
  have hp : Pushes z.matrix (0,-1) (z.F d) f := z.frame h d
  have hq : Pushes z.matrix (0,-1) (z.F t) g := z.frame h t
  have hf : f ∈ U := hp.regular.mpr hu
  have hf₀ := z.top h d
  have hD : 0 < det f 0 := by rw [←z.base h,(hp.eigenvalues _).2,hf₀.2.1]; exact sub_pos.mpr h.2.2.1
  have hT : 0 < tr f 0 := by rw [←z.base h,(hp.eigenvalues _).1,hf₀.2.2]; exact hd
  have hT' : 0 < tr g 0 := by rw [←z.base h,(hq.eigenvalues _).1,(z.top h t).2.2]; exact he
  have hv : vel f 0 = 0 := by rw [←z.base h,hp.forward,hf₀.1,act_zero,z.base h]
  have hfinite : (zeros g).Finite := by
    refine Zeros.finite (leading_of_good_infinity (fun he => hi (hq.inverse.infinity he))) ?_
    intro p hp hj
    exact hfin (hq.inverse.finite ⟨p,hp,.inl hj⟩)
  obtain ⟨K,hK,hside,hfar⟩ := z.above h hh
  obtain ⟨s,hs,hj,htr⟩ := tilt_join hf hT
  have hin : Within (Tilt.move f s) g K := by
    intro v hv
    have hy := hside _ (hv.imp_right (fun hp => subset_closure hp))
    have he : vel (Tilt.move f s) v = act (Tilt.matrix s) (vel f v) := SaddleForm.left_spec _ _ _ _
    rw [he,show wedge (vel g v) (act (Tilt.matrix s) (vel f v)) =
      (t-d)*v.1^2*(v.2+1)-s*(v.1*(v.2+1))^2 by
      unfold f g; rw [z.spec h,z.spec h]; unfold wedge act Tilt.matrix; ring]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hs.le (sq_nonneg _)).trans
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.le) (sq_nonneg _)) hy.le))
  have hstrict : StrictEnd (Tilt.move f s) g K := by
    intro v hv hn ha
    have hy := hfar _ hv hn
    have he : hom g v 0 = hom f v 0 := by unfold g f; rw [z.top_spec h,z.top_spec h]
    have hx : v.1 ≠ 0 := by
      intro he
      unfold ang Tilt.move at ha
      rw [SaddleForm.left_spec,show f = z.turn d from rfl,z.top_spec h] at ha
      simp [Tilt.matrix,act,he,hy.ne',(h.2.1.trans h.2.2.1).ne'] at ha
    rw [he,wedge_flip,Tilt.sign,show f = z.turn d from rfl,z.top_spec h]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos hs (sq_pos_of_ne_zero (mul_ne_zero hx hy.ne')))
  apply hK.excluded_inside hin hstrict hj.target_mem (Duet.Hyper.vacancy hj (hn.push hp))
    ((Tilt.fixed _ _).symm.subset hv) (by rw [Tilt.index]; exact hD) htr hT' hfinite
  intro p hK he
  have hp' : vel (z.turn d) p = 0 := (Tilt.fixed _ _).subset he
  rw [z.spec h] at hp' ⊢
  have hx : p.1 = 0 := (mul_eq_zero.mp (congrArg Prod.snd hp')).resolve_right (hside _ (.inr hK)).ne'
  simpa [hx] using hp'

theorem raise (h : z.Good) (hd : 0 < d+z.b) (ht : d ≤ t)
    (hu : z.F d ∈ U) (hn : NoOrbit (z.F d)) : z.F t ∈ U := by
  rcases ht.eq_or_lt with rfl|ht
  · exact hu
  have he : 0 < t+z.b := by linarith only [hd,ht]
  have ha := z.finite h he
  have hi := (z.infty h t).1
  apply (regular_iff _).mpr
  rintro (hh|hh|⟨v,T,hv,_⟩|hc)
  · exact ha hh
  · exact hi hh
  · obtain ⟨p,hp⟩ := round_orbit hv
    exact z.exclude h hd ht hu hn hp
  obtain ⟨N⟩ := network_of_circuit hc
  exact z.network h hd ht hu hn N

theorem ascend (h : z.Good) (hd : 0 < d+z.b) (hu : z.F d ∈ U) (hn : NoOrbit (z.F d)) :
    JoinedIn U (z.F d) (z.F z.high) := by
  rcases le_total d z.high with ht|ht
  · exact Twin.interval z.cont ht (fun t ht => z.raise h hd ht.1 hu hn)
  exact (Twin.interval z.cont ht (fun t ht => z.nodal h ht.1)).symm

end Chambers.AxisThree.Data

