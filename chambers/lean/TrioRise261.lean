import TrioData261
import PartialFloor261

/-! Once aligned, the only possible focus is the off-axis mark.
Moving the two axial nodes cannot affect the localized comparison. -/
open Set
noncomputable section
namespace Chambers.Trio.Data
open Chambers.Affine Chart Wheel
variable (z : Data) {d t : ℝ} {p : Plane} {K : Set Plane}

def matrix := scale z.s⁻¹
def turn (d : ℝ) := change z.matrix (0,-1) (z.F d)
theorem determinant_matrix : determinant z.matrix = z.s⁻¹ := by simp [determinant,wedge,matrix,scale]
theorem frame (h : z.Good) (d : ℝ) : Pushes z.matrix (0,-1) (z.F d) (z.turn d) :=
  change_spec _ _ _ (z.determinant_matrix.trans_ne (inv_ne_zero h.2.2.2.1))
theorem base (h : z.Good) : act z.matrix z.mark + (0,-1) = 0 := by
  ext <;> simp [matrix,scale_act,mark,h.2.2.2.1]
theorem hand (h : z.Good) (d : ℝ) : 0 < determinant z.matrix * Network.sense (z.F d) z.mark := by
  simp [determinant_matrix,Network.sense,jac,mark,F,Chart.rect,h.2.2.2.1]

theorem spec (h : z.Good) (d : ℝ) (p : Plane) :
    vel (z.turn d) p = (z.k*p.1^2+(z.b*(p.2+1)+d)*p.1 + (z.a-z.c*(p.2+1))*p.2,p.1*(p.2+1)) := by
  have he := (z.frame h d).forward (p.1,z.s*(p.2+1))
  have hm : act z.matrix (p.1,z.s*(p.2+1))+(0,-1) = p := by
    ext <;> simp [matrix,scale_act,h.2.2.2.1]
  rw [hm] at he
  rw [he]
  ext <;> simp [matrix,scale_act,F,rect_vel] <;> field_simp [h.2.2.2.1]
  ring

theorem floor (h : z.Good) (hp : p.2 = -1) (he : vel (z.turn t) p = 0) : 0 < det (z.turn t) p := by
  have hu := z.frame h t
  have hb : act z.matrix (p.1,0)+(0,-1) = p := by ext <;> simp [matrix,scale_act,hp]
  rw [←hb,(hu.eigenvalues _).2]
  exact (z.axis h ((frame_zeros hu _).mp (hb.symm ▸ he)) rfl).1

theorem only (h : z.Good) (he : vel (z.F d) p = 0) (hf : tr (z.F d) p^2 < 4*det (z.F d) p) :
    p = z.mark := by
  rcases z.cover h he with hy|hp|rfl
  · exact (hf.not_ge (z.axis h he hy).2).elim
  · exact hp
  linarith only [(z.corner h d).2,hf,sq_nonneg (tr (z.F d) z.side)]

theorem exclude (h : z.Good) (hd : 0 < d+z.b) (ht : d < t)
    (hu : z.F d ∈ U) (hn : NoOrbit (z.F d)) (hc : Round (z.F t) p K) : False := by
  have he := z.only h hc.zero hc.focus
  subst p
  let f := z.turn d
  let g := z.turn t
  have hp : Pushes z.matrix (0,-1) (z.F d) f := z.frame h d
  have hq : Pushes z.matrix (0,-1) (z.F t) g := z.frame h t
  obtain ⟨h0,hD,hT⟩ := z.top h d
  have hf : Node.Focus (jac (z.F d) z.mark) := by
    have ha := hc.focus
    rw [(z.top h t).2.1,(z.top h t).2.2] at ha
    rw [Node.Focus,trace_jac,determinant_jac,hD,hT]
    nlinarith only [ha,hd,ht]
  have hF := rotor_push h0 hf hp (z.base h) (z.hand h d)
  obtain ⟨hh,hs⟩ := hc.guard hq (z.base h) (z.hand h t)
  have hD' : 0 < det f 0 := by rw [←z.base h,(hp.eigenvalues _).2,hD]; exact sub_pos.mpr h.2.2.1
  have hT' : 0 < tr f 0 := by rw [←z.base h,(hp.eigenvalues _).1,hT]; exact hd
  let A := planeMap z.matrix (0,-1) '' K
  have hside (v : Plane) (hv : v ∈ closure (inner A)) : 0 < v.2+1 := by
    have hc : Horizontal g := fun p => congrArg Prod.snd (z.spec h t p)
    have hb := hh.above hc (fun u hu he hv => (hs _ hu hv).not_gt (z.floor h he hv)) hv
    linarith only [hb]
  have hin : PartialTurn f g A := by
    intro v hv
    have he : wedge (vel g v) (vel f v) = (t-d)*v.1^2*(v.2+1) := by
      unfold f g; rw [z.spec h,z.spec h]; unfold wedge; ring
    rw [he]; exact mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.le) (sq_nonneg _)) (hside _ hv).le
  have hfin : (zeros g).Finite := by
    refine Zeros.finite (leading_of_good_infinity (fun he => (z.infty h t).1 (hq.inverse.infinity he))) ?_
    intro p hp hj
    exact z.finite h (by linarith only [hd,ht]) (hq.inverse.finite ⟨p,hp,.inl hj⟩)
  refine hh.excluded_local hF (hp.regular.mpr hu) (hn.push hp) hD' hT' hin hfin ?_ hs
  intro p hK hp
  unfold f at hp
  unfold g
  rw [z.spec h] at hp ⊢
  have hx : p.1 = 0 := (mul_eq_zero.mp (congrArg Prod.snd hp)).resolve_right (hside _ hK).ne'
  simpa [hx] using hp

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
  have hh := z.interior h he N
  obtain ⟨p,hp⟩ := N.pivot_interior hi ha hh
  obtain ⟨K,hK⟩ := round_network hh hp
  exact z.exclude h hd ht hu hn hK

theorem ascend (h : z.Good) (hd : 0 < d+z.b) (hu : z.F d ∈ U) (hn : NoOrbit (z.F d)) :
    JoinedIn U (z.F d) (z.F z.high) := by
  rcases le_total d z.high with ht|ht
  · exact Twin.interval z.cont ht (fun t ht => z.raise h hd ht.1 hu hn)
  exact (Twin.interval z.cont ht (fun t ht => z.nodal h ht.1)).symm

end Chambers.Trio.Data
