import LastTypes261
import AscendEachStrong261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}


/-- The two saddle directions are the coordinate axes.
Their constant normal velocities are held in the last pair. -/
abbrev Site := Plane × Plane × Plane
namespace Site
variable (u : Site)
abbrev M := u.1.1
abbrev N := u.1.2
abbrev e := u.2.1.1
abbrev l := u.2.1.2
abbrev a := u.2.2.1
abbrev b := u.2.2.2
def emit : Coeff := ![u.a,u.e,0,1,u.M,0,u.b,0,u.l,0,u.N,1]
theorem eval (z : Plane) : vel u.emit z=
    (z.1*(z.1+u.M*z.2+u.e)+u.a,z.2*(u.N*z.1+z.2+u.l)+u.b) := by
  apply Prod.ext <;> simp [vel,hom,emit] <;> ring
theorem jacobian (z : Plane) : jac u.emit z=
    ((2*z.1+u.M*z.2+u.e,u.N*z.2),(u.M*z.1,u.N*z.1+2*z.2+u.l)) := by
  ext <;> simp [jac,emit] <;> ring
def flip : Site := (u.1.swap,u.2.1.swap,u.2.2.swap)
def switch : Matrix2 := ((0,1),(1,0))
theorem switch_vel : Pushes switch 0 u.emit u.flip.emit := by
  apply Binest.push_vel (by norm_num [switch,Affine.determinant,wedge])
  intro z
  simp only [eval,switch,act,add_zero,flip]
  ext <;> dsimp [M,N,e,l,a,b] <;> ring
theorem clockwise (hm : 0<u.M) (hn : 0<u.N) (h : CW u.emit m) : 0<m.1 ∧ m.2<0 := by
  have h₁ := h (1,0) (by simp)
  have h₂ := h (0,1) (by simp)
  rw [jacobian] at h₁ h₂
  simp [act,wedge] at h₁ h₂
  exact ⟨pos_of_mul_pos_right h₂ hm.le,neg_of_mul_neg_right h₁ hn.le⟩
end Site

abbrev twins (n : ℕ) : ℕ∞ × ℕ∞ := (n,n)
structure Canvas (u : Site) : Prop where
  hor : 1<u.M
  ver : 1<u.N
structure Ready (n : ℕ) (u : Site) (m : Plane) : Prop extends Canvas u where
  pure : Pure u.emit
  low : Low (twins n) u.emit m

theorem Ready.active {u : Site} (h : Ready n u m) : 0<m.1 ∧ m.2<0 :=
  Site.clockwise _ (zero_lt_one.trans h.hor) (zero_lt_one.trans h.ver) h.low.2

theorem degree (h : x∈Last.sector n 2 0) : leadingTag x.val=2 := by
  have he := Zeros.profile_index x.2.1
  have ha := h.1
  have hb := h.2.1
  unfold Last.pos at ha
  unfold Last.sad at hb
  omega

theorem direct (h : x∈Last.sector n 2 0) :
    ∃ (p : Raw) (a : Plane), Low (twins n) p.make a ∧ JoinedIn U x.val p.make ∧
      0<p.q ∧ p.q<1 ∧ p.C<0 ∧ 0<p.B^2+4*(1-p.q)*p.C := by
  have hm : Low (twins n) x.val 0 := ⟨⟨(occupied_focus x.2.2.2.2.2.1).1,
    by rw [x.2.2.2.1.2];norm_num,x.2.1,h.2.2⟩,x.2.2.2.2.1⟩
  have ht := source_three x.2.2.1
  have hd := degree h
  obtain ⟨p,a,hf,hj,hq,hk,_⟩ := Duets.larger_direct (x:=display (false,false) x) hm hd ht
  have he := tags_eq (mk_eq_of_joined hj.joined_subtype)
  have hh := (positive_definite _).mp (he.2.symm.trans hd)
  rw [Tests.spec] at hh
  exact ⟨p,a,hf,hj,hq,hk,((Tests.chart p).positive_coefficients hh).2,gap_three (he.1.symm.trans ht)⟩

end Chambers.Ascend.Dune
