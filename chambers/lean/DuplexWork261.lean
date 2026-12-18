import DuplexPrimitive261

/-! The exact derivative of the extended potential along
finite trajectories and along the invariant equator. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Dual.Weight
open FourCycles (wedge)
variable (w : Weight) {x : ℝ} {p : Plane} {z : ℝ → Plane} {u v t : ℝ}

def flow (w : Weight) := push w.a w.b w.c

theorem sheet (ht : HasDerivAt z (u,v) t) (hp : 0<w.dist (z t).1) :
    HasDerivAt (w.value ∘ z)
      ((w.dist (z t).1)^w.n*wedge (u,v) (w.flow (z t))+
       w.mass (z t).1*(z t).2^2*wedge (z t-(w.m,0)) (u,v)) t := by
  have hs : HasDerivAt (fun s => (z s).2) v t := ht.snd
  have a := (w.ar hp).comp t ht.fst
  have b := (w.br hp).comp t ht.fst
  have c := (w.cr hp).comp t ht.fst
  apply ((a.add ((b.fun_mul (hs.pow 2)).div_const 2)).add
    ((c.fun_mul (hs.pow 3)).div_const 3)).congr_deriv
  simp [flow,push,wedge,w.unfold_c,w.unfold_b hp];ring

theorem edge (ht : HasDerivAt z (u,v) t)
    (hp : ∀ s, w.dist (z s).1=0) :
    HasDerivAt (w.value ∘ z) (w.mass (z t).1*(z t).2^2*wedge (z t-(w.m,0)) (u,v)) t := by
  have hf (s) : 1+w.a*(z s).1=0 := by rw [←w.length,hp,mul_zero]
  have he (s) : (z s).1=(z t).1 :=
    mul_left_cancel₀ w.nonz (by linarith only [hf s,hf t])
  have hs : HasDerivAt (fun s => (z s).2) v t := ht.snd
  have hx : HasDerivAt (fun s => (z s).1) u t := ht.fst
  have hq : u=0 := hx.unique (by
    rw [show (fun s => (z s).1)=(fun _ => (z t).1) from funext he]; exact hasDerivAt_const _ _)
  have hb : w.B (z t).1=0 := by
    rw [B,hp,Real.zero_rpow (show w.n+1≠0 by linarith only [w.active]),mul_zero]
  have ha : w.value ∘ z=(fun s => w.A (z t).1+w.C (z t).1*(z s).2^3/3) := by
    funext s
    simp only [comp_apply,value,he s,hb,zero_mul,zero_div,add_zero]
  rw [ha]
  apply (((((hs.pow 3).const_mul _).div_const 3).const_add _)).congr_deriv
  simp [w.unfold_c,hb,wedge,hq];ring

theorem work (ht : HasDerivAt z p t)
    (hp : 0<w.dist (z t).1 ∨ ∀ s, w.dist (z s).1=0)
    (he : wedge p (w.flow (z t))=0) :
    HasDerivAt (w.value ∘ z) (w.mass (z t).1*(z t).2^2*wedge (z t-(w.m,0)) p) t := by
  obtain ⟨u,v⟩ := p
  rcases hp with hp|hp
  · simpa only [he,mul_zero,zero_add] using w.sheet ht hp
  exact w.edge ht hp
end Chambers.Dual.Weight
