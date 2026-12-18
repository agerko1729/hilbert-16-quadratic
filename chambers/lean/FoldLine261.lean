import FoldFrame261

/-! The separating line of the non-real marks in the fixed
frame. The transformed cut stays strict on the equator. -/
open Set
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel Chart.Pair
variable (a : Chambers.Twin.Pair) (M : Matrix2)

def lineA := a.μ*(M.2.2+a.μ*M.1.2)
def lineB := -a.μ*(M.2.1+a.μ*M.1.1)
def lineC (e : ℝ) := -(a.lineA M*(a.frameOffset M e).1+a.lineB M*(a.frameOffset M e).2+a.μ*a.ρ*determinant M)
def line (e : ℝ) := Wheel.side (a.lineA M) (a.lineB M) (a.lineC M e)

theorem line_apply (e : ℝ) (p : Plane) (z : ℝ) :
    a.line M e (act M p+z • a.frameOffset M e,z) = a.μ*determinant M*(p.1-a.ρ*z-a.μ*p.2) := by
  simp [line,Wheel.side,lineA,lineB,lineC,determinant,wedge,act];ring

theorem line_affine (e : ℝ) (p : Plane) :
    a.line M e (a.img M e p,1) = a.μ*determinant M*(p.1-a.ρ-a.μ*p.2) := by
  simpa [img] using a.line_apply M e p 1

theorem line_negative {e : ℝ} (hg : a.Good) (hn : a.Without e) {x y z : ℝ}
    (he : x-a.ρ*z-a.μ*y = 0) (hv : y ≠ 0 ∨ z ≠ 0) :
    (hom (a.form e) (x,y) z).1 = 0 ∧ (hom (a.form e) (x,y) z).2 < 0 := by
  have hw : hom (a.form e) (x,y) z = (0,a.cross*y^2+(e+a.B*a.ρ)*y*z-a.A*z^2) := by
    rw [show x = a.ρ*z+a.μ*y by linarith only [he]]
    ext <;> simp [form,hom,cross,B,A] <;> ring
  rw [hw]
  refine ⟨rfl,?_⟩
  have hA := a.A_pos hg
  rcases eq_or_ne y 0 with rfl|hy
  · have hz := hv.resolve_left (by simp)
    dsimp only;linarith only [mul_pos hA (sq_pos_of_ne_zero hz)]
  have hh := mul_neg_of_neg_of_pos (show (e+a.B*a.ρ)^2+4*a.cross*a.A < 0 from hn) (sq_pos_of_ne_zero hy)
  apply neg_of_mul_neg_right _ hA.le
  dsimp only
  linarith only [hh,sq_nonneg ((e+a.B*a.ρ)*y-2*a.A*z)]

namespace Frame
variable {a M} {e i : ℝ} (h : a.Frame M) (hg : a.Good) (hm : a.μ ≠ 0) (hn : a.Without e)
include h hg hm hn

theorem lineA_ne : a.lineA M ≠ 0 := by
  have hu := h.second (a.μ,1)
  have hh := a.line_negative hg hn (x:=a.μ) (y:=1) (z:=0) (by ring) (.inl one_ne_zero)
  rw [show hom (a.form 0) (a.μ,1) 0 = hom (a.form e) (a.μ,1) 0 from a.hom_same 0 e a.ρ _] at hu
  refine mul_ne_zero hm ?_
  intro he
  have ht : (act M (a.μ,1)).2 = 0 := by unfold act;dsimp only;linarith only [he]
  rw [ht,mul_zero] at hu
  have hr : M.2.2*(hom (a.form e) (a.μ,1) 0).2 = 0 := by
    simp only [act,hh.1] at hu;linarith only [hu]
  exact mul_ne_zero (h.normal hg hm).1 hh.2.ne hr

theorem line_up (q : Space) (hq : q ∈ disk) (he : a.line M e q = 0) :
    0 < a.line M e (compact (a.dest M e) q) := by
  let p := act (inv M) (q.1-q.2 • a.frameOffset M e)
  have hp : act M p+q.2 • a.frameOffset M e = q.1 := by unfold p;rw [act_inv _ _ h.direct.ne',sub_add_cancel]
  have hv := a.line_apply M e p q.2
  rw [hp,he] at hv
  have hv' := (mul_eq_zero.mp hv.symm).resolve_left (mul_ne_zero hm h.direct.ne')
  have hh : p.2 ≠ 0 ∨ q.2 ≠ 0 := by
    by_contra! h'
    have hu : p = 0 := Prod.ext (by rw [h'.1,h'.2] at hv';simpa using hv') h'.1
    rw [hu,act_zero,h'.2,zero_smul,zero_add] at hp
    have := hq.1
    simp [hp.symm,h'.2] at this
  obtain ⟨ha,hb⟩ := a.line_negative hg hn hv' hh
  have hspec := (h.push e).action (p,q.2)
  rw [ext_apply] at hspec;dsimp only [pairH] at hspec
  rw [hp] at hspec
  have hc : a.line M e (compact (a.dest M e) q) =
      a.line M e (act M (hom (a.form e) p q.2)+ (0:ℝ) • a.frameOffset M e,0) := by
    simp only [line,Wheel.side,compact,hspec,zero_smul,add_zero]
    unfold line Wheel.side at he
    linear_combination -(radial (a.dest M e) q)*he
  rw [hc,line_apply,ha]
  linarith only [mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_ne_zero hm) h.direct) hb]

theorem line_inside {K : Set Plane} {S : Set Space}
    (hc : Candidate (a.dest M e) (a.img M e (i,0)) K S) (hi : i^2 = 1)
    {p : Plane} (hp : a.img M e p ∈ Star (a.img M e (i,0)) K) :
    0 < i*(p.1-a.ρ-a.μ*p.2) := by
  let v := a.img M e (i,0)
  let k := a.line M e (v,1)
  have he : k = a.μ*determinant M*(i-a.ρ) := by simp [k,v,line_affine]
  have ht : 0 < i*(i-a.ρ) := by linarith only [hi,a.width hg hi]
  have hk : k ≠ 0 := he.trans_ne (mul_ne_zero (mul_ne_zero hm h.direct.ne') (right_ne_zero_of_mul ht.ne'))
  have hu := hc.cross (h.lineA_ne hg hm hn) (fun q hq => h.line_up hg hm hn _ (hc.disk hq))
  have hh (q : Space) : Wheel.side (k*a.lineA M) (k*a.lineB M) (k*a.lineC M e) q = k*a.line M e q := by
    unfold Wheel.side line Wheel.side;ring
  have hv := hc.span.side_star (a:=k*a.lineA M) (b:=k*a.lineB M) (c:=k*a.lineC M e)
    (fun q hq => by rw [hh];exact hu _ hq) (by rw [hh];exact mul_self_pos.mpr hk) _ hp
  rw [hh,he,line_affine,mul_mul_mul_comm] at hv
  exact Chart.Gain.chain ht (pos_of_mul_pos_right hv (mul_self_nonneg _))

end Frame
end Chambers.Twin.Pair
