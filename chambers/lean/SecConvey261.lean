import SecStartAngle261

/-! Strict comparison between different angular slices.
Varying the angle of a turned field remains a left
matrix change in the original coordinates. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair
open Node Node.Elliptic Chambers.Affine Wheel Gauge
variable {f g : Coeff} {a b c s t : ℝ} {A M N : Matrix2}

def Ahead (M N : Matrix2) := ∀ p : Plane,p≠0 → 0<wedge (act M p) (act N p)

theorem Ahead.near (h : Ahead M N) : ∀ᶠ w : Matrix2 × Matrix2 in 𝓝 (M,N), Ahead w.1 w.2 := by
  have hw : ∀ᶠ w : Matrix2 × Matrix2 in 𝓝 (M,N),
      ∀ p∈Metric.sphere (0:Plane) 1,0<wedge (act w.1 p) (act w.2 p) := by
    apply (isCompact_sphere (0:Plane) 1).eventually_forall_of_forall_eventually
    intro p hp
    have hn : p≠0 := by intro he;rw [he] at hp;simp at hp
    have hc : Continuous (fun z : (Matrix2 × Matrix2) × Plane =>
        wedge (act z.1.1 z.2) (act z.1.2 z.2)) := by unfold wedge act;fun_prop
    exact (hc.tendsto ((M,N),p)).eventually (eventually_gt_nhds (h _ hn))
  filter_upwards [hw] with w h p hp
  let k:=‖p‖⁻¹
  have hv : k • p∈Metric.sphere (0:Plane) 1 := by simp [norm_smul,k,norm_ne_zero_iff.mpr hp]
  have hu := h _ hv
  rw [act_scale,act_scale,show ∀ v u : Plane,wedge (k • v) (k • u)=k^2*wedge v u by intros;simp [wedge];ring] at hu
  exact pos_of_mul_pos_right hu (sq_nonneg _)

theorem Ahead.turn (h : Ahead M N) (f : Coeff) : Turns (leftPair f M) (leftPair f N) := by
  intro p;rw [SaddleForm.vel_left,SaddleForm.vel_left]
  by_cases hn : vel f p=0
  · left;simp [hn,act_zero]
  exact .inr (h _ hn)

theorem Ahead.start (hd : a^2<4*b) (ht : 0<t) (hN : determinant N≠0) : Ahead (compose (L a b t) N) N := by
  intro p hp
  have hn : act N p≠0 := by intro h;apply hp;rw [←inv_act N p hN,h,act_zero]
  rw [act_comp,wedge_eq]
  have h : SecWeak.Gap 1 b (-a) := ⟨one_pos,by simpa using hd⟩
  exact mul_pos ht (by simpa [SecWeak.D,sub_eq_add_neg] using h.pos hn)

theorem unmove (hh : Pushes A 0 (c • f) g) (hd : 0<determinant A) (hc : 0<c)
    (hr : Rotor g) (hs : Sole g) : Rotor f ∧ Sole f := by
  have he (p : Plane) : vel g (act A p)=act A (c • vel f p) := by
    simpa only [add_zero,vel,smul_hom] using hh.forward p
  have hm (p : Plane) : det g (act A p)=c^2*det f p := by
    simpa only [add_zero,smul_det] using (hh.eigenvalues p).2
  have hv {p : Plane} (hp : p≠0) : act A p≠0 := by intro h;apply hp;rw [←inv_act A p hd.ne',h,act_zero]
  have hz : vel f 0=0 := by
    by_contra hn
    have h := he 0
    rw [act_zero,hr.base] at h
    exact hv (smul_ne_zero hc.ne' hn) h.symm
  refine ⟨⟨hz,?_⟩,hz,?_,?_⟩
  · intro p hp
    have hu := hr.rot _ (hv hp)
    have he := hh.derivative 0
    rw [act_zero,add_zero] at he
    have hq : act (jac (c • f) 0) p=c • act (jac f 0) p := by ext <;> simp [jac,act] <;> ring
    unfold initial at hu ⊢
    rw [←act_comp,he,act_comp,hq,act_wedge,
      show ∀ v : Plane,wedge p (c • v)=c*wedge p v by intro v;simp [wedge];ring] at hu
    exact pos_of_mul_pos_right (pos_of_mul_pos_right hu hd.le) hc.le
  · have hu := hs.2.1
    rw [←act_zero A,hm] at hu
    exact pos_of_mul_pos_right hu (sq_nonneg _)
  intro p hp hn
  have hu := hs.2.2 (act A p) (by rw [he,hp,smul_zero,act_zero]) (hv hn)
  rw [hm] at hu
  exact neg_of_mul_neg_right hu (sq_nonneg _)

theorem carry_seen {L : Route} (hh : Pushes A 0 (c • f) g) (hd : 0<determinant A) (hc : 0<c)
    (hr : Rotor g) (hs : Sole g) {K : Set Plane} (hk : (field g).PeriodicOrbit K)
    (ht : t∈L.interval) (he : Turns f (L.F t)) : t∈L.seen := by
  have hG := (clockChange _ c hc.ne').symm.periodic (hh.conjugacy.symm.periodic hk)
  obtain ⟨hf,hs⟩ := unmove hh hd hc hr hs
  have hb := periodic_guard hf hs.2.1 hG (hs.surrounds _ hG)
  have hs := L.sole _ ht
  obtain ⟨G,hG,_⟩ := he.orbit hb (RegularRim.of_orbit hG) (L.rotor _ ht) (L.trace _ ht)
    hs.2.1 (Zeros.finite (leading_of_good_infinity (L.good _ ht)) hs.simple)
  obtain ⟨x,hx⟩ := L.crossing ht hG
  exact ⟨x,G,hx⟩

end Chambers.SecPair
