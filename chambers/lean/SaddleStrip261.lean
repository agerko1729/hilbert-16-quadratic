import Barriers261

/-! The two-saddle chart, with an arbitrary positive clock. The line
L=0 is either invariant or crossed in only one direction. In each
open half the squared distance in the linear coordinate C*x-A*y
from its saddle value cannot have a positive local maximum. -/
open Filter Set
open scoped Topology
namespace Chambers
noncomputable section

structure Strip where
  A : ℝ
  B : ℝ
  C : ℝ
  D : ℝ
  c : ℝ
  d : ℝ
  h : ℝ
  k : ℝ
  neg : A*D-B*C < 0
  concave : c+h^2 < 0
  sep : k^2 < 1
  disc : (d+2*h*k)^2 < 4*(-c-h^2)*(1-k^2)

namespace Strip

def L (S : Strip) (p : Plane) := p.1+S.h*p.2+S.k
def J (S : Strip) (p : Plane) := S.C*p.1-S.A*p.2
def P (S : Strip) (p : Plane) := p.1^2 - 1 + S.c*p.2^2 + S.d*p.2
def Q (S : Strip) (p : Plane) := p.2 * S.L p
def v (S : Strip) (p : Plane) : Plane := (S.A*S.P p+S.B*S.Q p, S.C*S.P p+S.D*S.Q p)
def orient (S : Strip) := -(S.A+S.h*S.C)
def margin (S : Strip) (y : ℝ) := (1-S.k^2)-(S.d+2*S.h*S.k)*y-(S.c+S.h^2)*y^2

theorem margin_pos (S : Strip) (y : ℝ) : 0 < S.margin y := by
  have hc : 0 < -S.c-S.h^2 := by linarith only [S.concave]
  apply (mul_pos_iff_of_pos_left (mul_pos (by norm_num : (0:ℝ)<4) hc)).mp
  rw [show 4*(-S.c-S.h^2)*S.margin y =
    (2*(-S.c-S.h^2)*y-(S.d+2*S.h*S.k))^2 +
      (4*(-S.c-S.h^2)*(1-S.k^2)-(S.d+2*S.h*S.k)^2) by unfold margin; ring]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sub_pos.mpr S.disc)

theorem P_eq (S : Strip) (p : Plane) :
    S.P p = S.L p*(p.1-S.h*p.2-S.k)-S.margin p.2 := by unfold P L margin; ring

theorem roots (S : Strip) {p : Plane} (he : S.v p = 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ p = (s,0) := by
  have h₁ : S.A*S.P p + S.B*S.Q p = 0 := congrArg Prod.fst he
  have h₂ : S.C*S.P p + S.D*S.Q p = 0 := congrArg Prod.snd he
  have hp : S.P p = 0 := by
    apply (mul_eq_zero.mp (show (S.A*S.D-S.B*S.C)*_ = 0 from ?_)).resolve_left S.neg.ne
    linear_combination S.D*h₁ - S.B*h₂
  have hq : S.Q p = 0 := by
    apply (mul_eq_zero.mp (show (S.A*S.D-S.B*S.C)*_ = 0 from ?_)).resolve_left S.neg.ne
    linear_combination S.A*h₂ - S.C*h₁
  have hn : S.L p ≠ 0 := by
    intro h
    rw [P_eq,h,zero_mul,zero_sub,neg_eq_zero] at hp
    exact (S.margin_pos _).ne' hp
  have hy : p.2 = 0 := (mul_eq_zero.mp hq).resolve_right hn
  refine ⟨p.1,?_,Prod.ext rfl hy⟩
  simpa [P,hy,sub_eq_zero,sq_eq_one_iff] using hp

structure Flow (S : Strip) (z : ℝ → Plane) (m : ℝ → ℝ) : Prop where
  smooth : Differentiable ℝ m
  pos : ∀ t, 0 < m t
  dx : ∀ t, HasDerivAt (fun s => (z s).1) (m t * (S.v (z t)).1) t
  dy : ∀ t, HasDerivAt (fun s => (z s).2) (m t * (S.v (z t)).2) t
  move : ∀ t, S.v (z t) ≠ 0

namespace Flow
variable {S : Strip} {z : ℝ → Plane} {m : ℝ → ℝ} (F : S.Flow z m)
include F

theorem differentiable : Differentiable ℝ z :=
  fun t => ((F.dx t).prodMk (F.dy t)).differentiableAt

theorem ordered : Barrier.Ordered (fun t => S.L (z t)) S.orient := by
  let a := fun t => m t*((S.A+S.h*S.C)*((z t).1-S.h*(z t).2-S.k)+(S.B+S.h*S.D)*(z t).2)
  let b := fun t => m t * S.margin (z t).2
  have hc := F.differentiable.continuous
  have hm := F.smooth.continuous
  apply Barrier.ordered_of_forcing (a:=a) (b:=b)
  · unfold a; fun_prop
  · intro t; exact mul_pos (F.pos t) (S.margin_pos _)
  intro t
  apply ((((F.dx t).add ((F.dy t).const_mul S.h)).add_const S.k)).congr_deriv
  simp only [v,P_eq,Q,a,b,orient]
  ring

theorem dJ (t : ℝ) :
    HasDerivAt (fun s => S.J (z s)) (m t*(S.B*S.C-S.A*S.D)*(z t).2*S.L (z t)) t := by
  apply (((F.dx t).const_mul S.C).sub ((F.dy t).const_mul S.A)).congr_deriv
  simp only [v,Q]
  ring

/-- A return in either open half is impossible. The branch label s
is +1 or -1 and equals the saddle abscissa in this half. -/
theorem exclude (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hl : ∀ t, 0 < s*S.L (z t))
    (he : Barrier.Ends (fun t => (S.J (z t)-s*S.C)^2))
    (hx : Barrier.Ends (fun t => ((z t).1-s)^2)) : False := by
  let u := fun t => S.J (z t)-s*S.C
  let g := fun t => (u t)^2
  let M := fun t => 2*u t*m t*(S.B*S.C-S.A*S.D)*S.L (z t)
  have hδ : 0 < S.B*S.C-S.A*S.D := by linarith only [S.neg]
  have hn (t : ℝ) : S.L (z t) ≠ 0 := right_ne_zero_of_mul (hl t).ne'
  have hd (t : ℝ) : HasDerivAt g (M t*(z t).2) t := by
    apply (((F.dJ t).sub_const (s*S.C)).pow 2).congr_deriv
    simp only [M,u]
    ring
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hm : Differentiable ℝ M := by
    have h := F.smooth
    have hz := F.differentiable
    unfold M u L J
    fun_prop
  have eu : ∀ t, u t = 0 := by
    intro t
    by_contra hu
    obtain ⟨v,hv,hp⟩ := Barrier.positive_max (u:=g) he hc (sq_pos_of_ne_zero hu)
    have hu' : u v ≠ 0 := by intro h; simp [g,h] at hp
    have hv0 : M v ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hu')
        (F.pos v).ne') hδ.ne') (hn v)
    have hy : (z v).2 = 0 := (mul_eq_zero.mp (hv.hasDerivAt_eq_zero (hd v))).resolve_left hv0
    have hL : 0 < ((z v).1+s)*S.L (z v) := by
      have he' := hl v
      rw [L,hy,mul_zero,add_zero] at he' ⊢
      rcases hs with h|h
      · rw [h,one_mul] at he'
        rw [h]
        refine mul_pos ?_ he'
        nlinarith only [S.sep,he']
      · rw [h,neg_one_mul,neg_pos] at he'
        rw [h]
        refine mul_pos_of_neg_of_neg ?_ he'
        nlinarith only [S.sep,he']
    have heq : deriv (deriv g) v = M v * (m v * (S.v (z v)).2) := by
      have he' : deriv g = fun t => M t*(z t).2 := funext fun t => (hd t).deriv
      rw [he']
      have H := (((hm v).hasDerivAt).mul (F.dy v)).deriv
      change deriv (fun t => M t*(z t).2) v = _ at H
      simpa only [hy,mul_zero,zero_add] using H
    have he' : M v * (m v * (S.v (z v)).2) =
        2*(S.B*S.C-S.A*S.D)*(m v)^2*(u v)^2*(((z v).1+s)*S.L (z v)) := by
      simp only [M,u,J,Strip.v,P,Q,hy]
      rcases hs with h | h <;> rw [h] <;> ring
    have hx' := Barrier.second_nonpos hv hc.continuousAt
    rw [heq,he'] at hx'
    exact hx'.not_gt (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hδ)
      (sq_pos_of_pos (F.pos v))) (sq_pos_of_ne_zero hu')) hL)
  have ey (t : ℝ) : (z t).2 = 0 := by
    have hh : (fun t => S.J (z t)) = (fun _ => s*S.C) := funext fun v => sub_eq_zero.mp (eu v)
    have eqn := (F.dJ t).deriv
    rw [hh,deriv_const] at eqn
    have h' := (mul_eq_zero.mp eqn.symm).resolve_right (hn t)
    exact (mul_eq_zero.mp h').resolve_left (mul_pos (F.pos t) hδ).ne'
  apply Barrier.cannot_return (u:=fun t => (z t).1-s) hx
  intro t
  rw [((F.dx t).sub_const s).deriv]
  apply mul_ne_zero (F.pos t).ne'
  intro h
  have eh := (F.dy t).deriv
  rw [show (fun t => (z t).2) = fun _ => 0 from funext ey,deriv_const] at eh
  exact F.move t (Prod.ext h ((mul_eq_zero.mp eh.symm).resolve_left (F.pos t).ne'))

theorem no_periodic {T : ℝ} (hT : 0 < T) (hp : Function.Periodic z T) : False := by
  have hd := F.differentiable.continuous
  have hc : Continuous (fun t => S.L (z t)) := by unfold L; fun_prop
  have hr (u : Plane → ℝ) : Barrier.Ends (fun t => u (z t)) :=
    .inl ⟨T,hT,fun t => congrArg u (hp t)⟩
  have he (s : ℝ) (hs : s = 1 ∨ s = -1) (hl : ∀ t, 0 < s*S.L (z t)) : False :=
    F.exclude s hs hl (hr (fun p => (S.J p-s*S.C)^2)) (hr (fun p => (p.1-s)^2))
  rcases F.ordered.periodic hc (fun t => congrArg S.L (hp t)) hT with h|h|h
  · exact he 1 (.inl rfl) (by simpa using h)
  · exact he (-1) (.inr rfl) (by simpa using h)
  · apply Barrier.cannot_return (u:=fun t => (z t).2) (hr (fun p => p.2^2))
    intro t h'
    have eqn := (F.dy t).deriv
    rw [h'] at eqn
    have hy := (mul_eq_zero.mp eqn.symm).resolve_left (F.pos t).ne'
    have hx : (S.v (z t)).1 = 0 := by
      have hh := (((F.dx t).add ((F.dy t).const_mul S.h)).add_const S.k).deriv
      change deriv (fun t => S.L (z t)) t = _ at hh
      rw [show (fun t => S.L (z t)) = (fun _ => 0) from funext h,deriv_const,hy,
        mul_zero,mul_zero,add_zero] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left (F.pos t).ne'
    exact F.move t (Prod.ext hx hy)

theorem no_loop {s : ℝ} (hs : s = 1 ∨ s = -1)
    (ha : Tendsto z atBot (𝓝 (s,0))) (hb : Tendsto z atTop (𝓝 (s,0))) : False := by
  have hc : Continuous S.L := by unfold L; fun_prop
  have hu := (hc.tendsto (s,0)).comp ha
  have hv := (hc.tendsto (s,0)).comp hb
  have hp (t : ℝ) : 0 < s * S.L (z t) := by
    rcases hs with h|h
    · have he : 0 < S.L (s,0) := by simp only [L,mul_zero,add_zero,h]; nlinarith only [S.sep]
      rw [h,one_mul]
      exact F.ordered.positive_ends hu hv he he t
    · have he : 0 < -S.L (s,0) := by simp only [L,mul_zero,add_zero,h]; nlinarith only [S.sep]
      rw [h,neg_one_mul]
      exact F.ordered.neg.positive_ends hu.neg hv.neg he he t
  have hr (u : Plane → ℝ) (hc : Continuous u) (h : u (s,0)=0) :
      Barrier.Ends (fun t => u (z t)) := by
    have hu := hc.tendsto (s,0)
    rw [h] at hu
    exact .inr ⟨hu.comp ha, hu.comp hb⟩
  apply F.exclude s hs hp
  · exact hr (fun p => (S.J p-s*S.C)^2) (by unfold J; fun_prop) (by simp [J,mul_comm])
  · exact hr (fun p => (p.1-s)^2) (by fun_prop) (by simp)

theorem order_ends {p q : Plane} (hp : S.v p = 0) (hq : S.v q = 0)
    (ha : Tendsto z atBot (𝓝 p)) (hb : Tendsto z atTop (𝓝 q)) :
    S.orient * p.1 < S.orient * q.1 := by
  obtain ⟨s,hs,rfl⟩ := S.roots hp
  obtain ⟨t,ht,rfl⟩ := S.roots hq
  have hc : Continuous S.L := by unfold L; fun_prop
  have hu := (hc.tendsto (s,0)).comp ha
  have hv := (hc.tendsto (t,0)).comp hb
  have hplus : 0 < S.L (1,0) := by simp only [L,mul_zero,add_zero]; nlinarith only [S.sep]
  have hminus : S.L (-1,0) < 0 := by simp only [L,mul_zero,add_zero]; nlinarith only [S.sep]
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl
  · exact (F.no_loop (.inl rfl) ha hb).elim
  · have h := F.ordered.neg.opposite_ends hu.neg hv.neg
      (neg_neg_of_pos hplus) (neg_pos.mpr hminus)
    dsimp only; linarith only [h]
  · have h := F.ordered.opposite_ends hu hv hminus hplus
    dsimp only; linarith only [h]
  · exact (F.no_loop (.inr rfl) ha hb).elim

end Flow
end Strip
end
end Chambers
