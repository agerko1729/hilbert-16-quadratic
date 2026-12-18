import AscendBasinShove261

/-! Positive time and coordinate dilations conjugate
the marked first return on the positive horizontal ray. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Shear
open FourCycles Confinement
open Bautin (model)
variable {p : Params} {s x : ℝ} {m : Plane}
def F (p : Params) (s : ℝ) := Shove.tilted (model p) (ε p s)
theorem launches (r : ℝ) : send p s (launch m r)=launch (send p s m) (s*r) := by
  simp [coords,launch,mul_add]

theorem eval_send (h : 1<p.A) (hs : 0<s) (z : Plane) :
    (push p s).field.eval (send p s z)=send p s (s • (F p s).eval z) := by
  rw [evalu,send,(pushes h hs).forward,apply_amend,F,Shove.tilted_eval]
  simp [send,Shove.force,Affine.act,mat,mul_add]

theorem carry (h : 1<p.A) (hs : 0<s) (hr : HasRay (F p s) m x) :
    HasRay (push p s).field (send p s m) (s*x) ∧
      δ (push p s) (send p s m) (s*x)=s*Confinement.delta (F p s) m x := by
  have hn := N_pos h hs
  let G := (push p s).field
  let a := send p s m
  have hv (r : ℝ) : (G.eval (launch a (s*r))).2=N p s*(s*((F p s).eval (launch m r)).2) := by
    rw [←launches,eval_send h hs,coords]
    rfl
  have hd (z : Plane) (hz : send p s z∈markRay a) : z∈markRay m := by
    obtain ⟨u,hu,he⟩ := hz
    refine ⟨u/s,div_pos hu hs,?_⟩
    apply (pushes h hs).conjugacy.map.injective
    change send p s (launch m (u/s))=send p s z
    rw [launches,mul_div_cancel₀ _ hs.ne']
    exact he
  let r := rayReturn (F p s) m x
  have hh : G.FirstHit (markRay a) (launch a (s*x)) (launch a (s*r)) := by
    obtain ⟨T,hT,z,h₀,h₁,hz,ht⟩ := hr.hit
    refine ⟨T/s,div_pos hT hs,fun t => send p s (z (t*s)),?_,?_,?_,?_⟩
    · simp only [zero_mul,h₀,launches,a]
    · simp only [div_mul_cancel₀ _ hs.ne',h₁,launches,a,r]
    · intro t ht
      have hv := hz _ ⟨mul_nonneg ht.1 hs.le,(le_div_iff₀ hs).mp ht.2⟩
      have hw : HasDerivAt (fun t => t*s) s t := by simpa using (hasDerivAt_id' t).mul_const s
      have h' : HasDerivAt (fun t => z (t*s)) (s • (F p s).eval (z (t*s))) t := hv.scomp t hw
      have hl : HasDerivAt (fun t => (z (t*s)).1) (s*((F p s).eval (z (t*s))).1) t := h'.fst
      have hr : HasDerivAt (fun t => (z (t*s)).2) (s*((F p s).eval (z (t*s))).2) t := h'.snd
      change HasDerivAt (fun t => send p s (z (t*s))) ((push p s).field.eval (send p s (z (t*s)))) t
      rw [eval_send h hs]
      simp only [coords]
      exact (hl.const_mul s).prodMk (hr.const_mul (N p s))
    exact fun u hu he => ht _ ⟨mul_pos hu.1 hs,(lt_div_iff₀ hs).mp hu.2⟩ (hd _ he)
  have hj := rayReturn_eq (mul_pos hs hr.pos') hh
  refine ⟨⟨mul_pos hs hr.pos,hj.symm ▸ mul_pos hs hr.pos',?_,?_,hj.symm ▸ hh⟩,?_⟩
  · rw [hv]; exact mul_ne_zero hn.ne' (mul_ne_zero hs.ne' hr.start)
  · rw [hj,hv];exact mul_ne_zero hn.ne' (mul_ne_zero hs.ne' hr.stop)
  unfold δ Confinement.delta
  rw [hj]
  ring

end Chambers.Ascend.Basin.Shear