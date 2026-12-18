import HoldOrbit261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g:Coeff} {K:Set Plane}
theorem Rotor.spin_close (h:Rotor f) : ∀ᶠ w : Coeff×Plane in 𝓝 (f,0),
    vel w.1 0=0 → w.2≠0 → 0<spin w.1 w.2 := by
  have hs : 0 < (jac f 0).1.2 := by simpa [initial,act,wedge] using h.rot (1,0) (by simp)
  have he : tr f 0 ^2 < 4*det f 0 := by
    by_contra! hn
    obtain ⟨v,hv,he⟩ := Collar.eigen hn
    exact (h.rot _ hv).ne' he
  let p:=fun w : Coeff×Plane=>(1/2:ℝ) • w.2
  have hc : Continuous (fun w:Coeff×Plane=>(jac w.1 (p w)).1.2) := by unfold p jac;fun_prop
  have ht : Continuous (fun w:Coeff×Plane=> tr w.1 (p w)^2) := by unfold p tr;fun_prop
  have hd : Continuous (fun w:Coeff×Plane=> 4*det w.1 (p w)) := by unfold p det;fun_prop
  have hz:p (f,0)=0:=smul_zero _
  have hv : 0<(jac f (p (f,0))).1.2 := by rwa [hz]
  have hj : tr f (p (f,0))^2<4*det f (p (f,0)):= by rwa [hz]
  filter_upwards [hc.continuousAt.eventually_const_lt hv,ht.continuousAt.eventually_lt hd.continuousAt hj]
    with w hs hh hbase hn
  have hf : Node.Focus (jac w.1 (p w)) := by rwa [Node.Focus,trace_jac,determinant_jac]
  have hm : vel w.1 w.2=act (jac w.1 (p w)) w.2 := by
    have h₁:=congrArg Prod.fst hbase
    have h₂:=congrArg Prod.snd hbase
    simp [vel,hom] at h₁ h₂
    ext <;> simp [p,vel,hom,act,jac,h₁,h₂] <;> ring
  rw [spin,hm]
  exact pos_of_mul_pos_right (hf.sign hn) hs.le
namespace Deform
variable {L:Deform}
theorem pushes.near (h:L.pushes f K) (hg:Guard g K) (hr:Rotor f) :
    ∀ᶠ k in 𝓝 f,vel k 0=0 → L.pushes k K:=by
  have hs:Continuous (fun w:Coeff×Plane=>spin w.1 w.2) := by unfold spin wedge vel hom;fun_prop
  let J:=fun w:Coeff×Plane=>w.2.1*(vel w.1 w.2).1+w.2.2*(vel w.1 w.2).2
  have hj:Continuous J:=by unfold J vel hom;fun_prop
  have he {w:Coeff×Plane} {r:ℝ} (hv:vel w.1 w.2=r • w.2): J w=r*Affine.sq w.2:=by
    rw [show J w=w.2.1*(vel w.1 w.2).1+w.2.2*(vel w.1 w.2).2 from rfl,hv];simp [Affine.sq];ring
  have hy : ∀ᶠ k in 𝓝 f,∀p∈L.disk K,vel k 0=0 → p≠0 → spin k p≠0 ∨ 0<J (k,p):=by
    apply (L.proper _ hg.compact_inner).eventually_forall_of_forall_eventually
    intro p hp
    rcases eq_or_ne p 0 with rfl|hn
    · exact hr.spin_close.mono (fun _ h hz hn=>.inl (h hz hn).ne')
    rcases ne_or_eq (spin f p) 0 with hx|hx
    · exact ((hs.continuousAt (x:=(f,p))).eventually_ne hx).mono fun _ h _ _=>.inl h
    obtain ⟨r,hh⟩:=Equator.proportional hn hx
    have hv:0<J (f,p):=by rw [he (w:=(f,p)) hh];exact mul_pos (h _ hp hn r hh) (sq_pos hn)
    exact (hj.continuousAt.eventually_const_lt hv).mono (fun _ h _ _=>.inr h)
  filter_upwards [hy] with k hy hz p hp hn r hh
  rcases hy _ hp hz hn with hx|hx
  · exact (hx (by rw [spin,hh,wedge_scale₂,wedge_fixed,mul_zero])).elim
  rw [he (w:=(k,p)) hh] at hx
  exact pos_of_mul_pos_left hx (sq_pos hn).le
end Deform
end Chambers.Wheel