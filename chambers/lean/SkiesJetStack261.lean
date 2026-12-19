import SkiesJetSigns261
open Set
noncomputable section
namespace Chambers.Skies.Median.Jet
structure Stack where
  f : R
  g : R
  h : R
  j : R
  d : D f g
  e : D g h
  l : D h j
def blend (P Q : Stack) (c:ℝ) : Stack where
  f x := P.f x+c*Q.f x
  g x := P.g x+c*Q.g x
  h x := P.h x+c*Q.h x
  j x := P.j x+c*Q.j x
  d x hx := (P.d x hx).add ((Q.d x hx).const_mul c)
  e x hx := (P.e x hx).add ((Q.e x hx).const_mul c)
  l x hx := (P.l x hx).add ((Q.l x hx).const_mul c)
namespace Stack
variable (P : Stack)
def t (x:ℝ) := P.f 1+(x-1)*P.g 1+(x-1)^2*P.h 1/2
def u (x:ℝ) := P.g 1+(x-1)*P.h 1
def e₀ (x:ℝ) := P.f x-P.t x
def e₁ (x:ℝ) := P.g x-P.u x
def e₂ (x:ℝ) := P.h x-P.h 1
theorem diff : D P.t P.u := by
  intro x _
  have hh := (hasDerivAt_id' x).sub_const 1
  unfold t u
  convert ((hh.mul_const (P.g 1)).const_add (P.f 1)).add (((hh.pow 2).mul_const (P.h 1)).div_const 2) using 1
  ring
theorem tilt : D P.u (fun _=>P.h 1) := by
  intro x _
  unfold u
  simpa only [one_mul] using ((((hasDerivAt_id' x).sub_const 1).mul_const (P.h 1)).const_add (P.g 1))
theorem ladder : Ladder P.e₀ P.e₁ P.e₂ P.j :=
  ⟨fun x hx=>(P.d x hx).sub (P.diff x hx),fun x hx=>(P.e x hx).sub (P.tilt x hx),
    fun x hx=>(P.l x hx).sub_const _,by simp [e₀,t],by simp [e₁,u],by simp [e₂]⟩
theorem linear (Q : Stack) (c x:ℝ) : (blend P Q c).e₀ x=P.e₀ x+c*Q.e₀ x := by
  unfold e₀ t blend;dsimp;ring
end Stack

structure Power where
  a : ℝ
  b : ℝ
  c : ℝ
  k : ℝ
namespace Power
variable (P : Power)
def funOf (x:ℝ) := (P.a*x^2+P.b*x+P.c)*x^P.k
def next : Power := ⟨(P.k+2)*P.a,(P.k+1)*P.b,P.k*P.c,P.k-1⟩
theorem diff : D P.funOf P.next.funOf := by
  intro x hx
  have hh := (((hasDerivAt_id' x).pow 2).const_mul P.a).add ((hasDerivAt_id' x).const_mul P.b)
  have hg := Real.hasDerivAt_rpow_const (p:=P.k) (.inl hx.ne')
  unfold funOf next
  convert (hh.add_const P.c).mul hg using 1
  (dsimp;rw [Real.rpow_sub_one hx.ne'];field_simp;ring)
def stack : Stack := ⟨P.funOf,P.next.funOf,P.next.next.funOf,P.next.next.next.funOf,
  P.diff,P.next.diff,P.next.next.diff⟩
theorem high (x:ℝ) : P.stack.j x=P.k*((P.k+1)*(P.k+2)*P.a*x^2+(P.k-1)*(P.k+1)*P.b*x+
    (P.k-1)*(P.k-2)*P.c)*x^(P.k-3) := by
  unfold stack next funOf;dsimp;rw [show P.k-1-1-1=P.k-3 by ring];ring
end Power
end Chambers.Skies.Median.Jet