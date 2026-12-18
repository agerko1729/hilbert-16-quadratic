import EllipticChart261

/-! The existence of a usable sole-direction chart is an
open condition, including on the zero-trace hypersurface. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Node.Elliptic
open Chambers.Affine Chart
variable {f g : Coeff} {A : Matrix2} {u : Plane}

def Range (g : Coeff) :=
  (g 3<0 ∨ 1<g 3) ∧ (g 4)^2+4*(1-g 3)*g 5<0 ∧ g 3≠ -(1/2) ∧ g 3≠ -1 ∧ g 4≠0

def Usable (f : Coeff) := ∃ A u g, 0<determinant A ∧ Pushes A u f g ∧ Rect g ∧ Range g

theorem Range.near (h : Range f) : ∀ᶠ g in 𝓝 f, Range g := by
  have c (i : Fin 12) : ContinuousAt (fun g : Coeff => g i) f := (continuous_apply i).continuousAt
  have hd : Continuous (fun g : Coeff => (g 4)^2+4*(1-g 3)*g 5) := by fun_prop
  have hv : ∀ᶠ g in 𝓝 f, g 3<0 ∨ 1<g 3 := by
    rcases h.1 with h|h
    · exact ((c 3).eventually_lt_const h).mono fun _ h => .inl h
    exact ((c 3).eventually_const_lt h).mono fun _ h => .inr h
  exact hv.and ((hd.continuousAt.eventually_lt_const h.2.1).and
    (((c 3).eventually_ne h.2.2.1).and
      (((c 3).eventually_ne h.2.2.2.1).and ((c 4).eventually_ne h.2.2.2.2))))

theorem Usable.pull (h : Usable g) (hp : Pushes A u f g) (hd : 0<determinant A) : Usable f := by
  obtain ⟨B,v,k,hB,hk,hr,hh⟩ := h
  exact ⟨_,_,_,by rw [det_comp];exact mul_pos hB hd,hp.comp hk,hr,hh⟩

theorem near_rect (h : Rect f) (hv : Range f) : ∀ᶠ g in 𝓝 f, Usable g := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  have hn : f 10 ≠ 0 := by rw [h₄];exact one_ne_zero
  have hq : 1-f 3≠0 := by rcases hv.1 with h|h <;> linarith
  have hh : Chambers.turn f (1,0)≠0 := by simpa [Chambers.turn,h₄] using hq
  obtain ⟨r,he,hr,hs⟩ := root_branch' hh (by simp) (by simp [ang,hom,h₃])
  let M := fun g => align (r g)
  let G := fun g => change (M g) 0 g
  have hM : M f=Id2 := by simp [M,align,he,Id2]
  have he' : G f=f := by rw [show G f=change (M f) 0 f from rfl,hM,change_id]
  have hmc : ContinuousAt M f := by unfold M align;fun_prop
  have hgc : ContinuousAt G f := change_contAt hmc continuousAt_const continuousAt_id (by rw [hM];exact id_pos.ne')
  have hc (i : Fin 12) : ContinuousAt (fun g : Coeff => g i) f := (continuous_apply i).continuousAt
  have hpc : ContinuousAt process f := by
    apply change_contAt (M := shear) (v := offset) _ _ continuousAt_id (shear_direct hn).ne'
    · exact ((hc 10).prodMk continuousAt_const).prodMk ((hc 11).prodMk (hc 10))
    exact ((hc 8).sub (((hc 7).mul (hc 11)).div (hc 10) hn)).prodMk (hc 7)
  have he'' : process f=f := by
    rw [process,show shear f=Id2 by simp [shear,Id2,h₄,h₅],
      show offset f=0 by simp [offset,h₁,h₂],change_id]
  have hl : Tendsto G (𝓝 f) (𝓝 f) := by simpa only [he'] using hgc.tendsto
  have hk : Tendsto process (𝓝 f) (𝓝 f) := by simpa only [he''] using hpc.tendsto
  filter_upwards [hs,hl.eventually ((hc 10).eventually_ne hn),(hk.comp hl).eventually hv.near] with g hs hn hr
  have hm : 0<determinant (M g) := (align_det _).symm ▸ sq_pos hs.1
  have hp : Pushes (M g) 0 g (G g) := change_spec _ _ _ hm.ne'
  have he := hp.angular (r g)
  rw [show act (M g) (r g)=(Affine.sq (r g),0) from align_edge _,hs.2,mul_zero] at he
  simp [ang,hom,(sq_pos hs.1).ne'] at he
  have hd := shear_direct hn
  exact Usable.pull ⟨_,_,_,hd,change_spec _ _ _ hd.ne',processed hn he,hr⟩ hp hm

theorem Usable.near (h : Usable f) : ∀ᶠ g in 𝓝 f, Usable g := by
  obtain ⟨A,u,k,hd,hp,hr,hv⟩ := h
  have ht : Tendsto (change A u) (𝓝 f) (𝓝 k) := by
    rw [hp.unique (change_spec _ _ _ hd.ne')]
    exact (change_contAt continuousAt_const continuousAt_const continuousAt_id hd.ne').tendsto
  filter_upwards [ht.eventually (near_rect hr hv)] with g hg
  exact hg.pull (change_spec _ _ _ hd.ne') hd

end Chambers.Node.Elliptic
