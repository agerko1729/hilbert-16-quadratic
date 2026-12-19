import AscendDuneSound261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}


/-- Scale, angular coefficients and one trace coordinate held fixed on the
path to a vanishing axis constant. -/
structure Shore where
  s : ℝ
  M : ℝ
  N : ℝ
  c : ℝ
  size : 0<s
  hor : 1<M
  ver : 1<N
  trace : 1<c
namespace Shore
variable (w : Shore) {v t y : ℝ} {z : Plane}

def site (v t : ℝ) : Site :=
  ((w.M,w.N),(w.s*(w.M-2*v+w.c),w.s*(1-t-w.N*v)),(w.s^2*v*(v-w.c),-w.s^2*t))
def mark (v : ℝ) : Plane := (w.s*v,-w.s)
def H := w.M*w.N
def line (v t y : ℝ) := v+(y-1)*(1+t/y)/w.N
def row (v t y : ℝ) : Plane := (w.s*w.line v t y,-w.s*y)
def test (v t y : ℝ) := w.H*v-(1+t/y)*w.c+(w.H-1-t/y)*(y-1)*(1+t/y)/w.N
def grad (t y : ℝ) := (w.H-1+(w.N*w.c+w.H-2+t)*t/y^2-2*t^2/y^3)/w.N

theorem canvas (v t : ℝ) : Canvas (w.site v t) := ⟨w.hor,w.ver⟩
theorem pos : 0<w.N := zero_lt_one.trans w.ver
theorem big : 1<w.H := sub_pos.mp ((w.canvas 0 0).prod)
theorem head (v t : ℝ) : w.row v t 1=w.mark v := by simp [row,mark,line]
theorem expand (hy : y≠0) :
    w.N*w.test v t y=w.N*w.H*v-w.N*w.c-(w.H-1)+(w.H-2)*t+
      (w.H-1)*y-(w.N*w.c+w.H-2+t)*(t/y)+(t/y)^2 := by
  unfold test;field_simp [w.pos.ne'];ring
theorem glue (v t y : ℝ) :
    w.test v t y=(w.H-1-t/y)*w.line v t y+(1+t/y)*(v-w.c) := by
  unfold test line;ring
theorem move (hy : y≠0) :
    vel (w.site v t).emit (w.row v t y)=(-w.s^2*(y-1)*w.test v t y/w.N,0) := by
  rw [Site.eval]
  ext <;> dsimp [row,line,site,Site.M,Site.N,Site.e,Site.l,Site.a,Site.b,test,H] <;> field_simp [w.pos.ne'] <;> ring
theorem det_row (hy : y≠0) :
    det (w.site v t).emit (w.row v t y)=w.s^2*y*(w.test v t y+(y-1)*w.grad t y) := by
  rw [←determinant_jac,Site.jacobian]
  dsimp [Affine.determinant,wedge,site,Site.M,Site.N,Site.e,Site.l,row,line,test,grad,H]
  field_simp [w.pos.ne'];ring
theorem center (v t : ℝ) : vel (w.site v t).emit (w.mark v)=0 := by
  rw [←w.head v t,w.move one_ne_zero];simp
theorem trace_center (v t : ℝ) : tr (w.site v t).emit (w.mark v)=w.s*(w.c-1-t) := by
  rw [tr_emit];dsimp [mark,site,Site.M,Site.N,Site.e,Site.l];ring

theorem phase (h : vel (w.site v t).emit z=0) (hl : z.2≠0) :
    ∃ y,y≠0 ∧ z=w.row v t y ∧ (y=1 ∨ w.test v t y=0) := by
  let y:= -z.2/w.s
  have hy : y≠0 := div_ne_zero (neg_ne_zero.mpr hl) w.size.ne'
  have hw : z.2= -w.s*y := by unfold y;field_simp [w.size.ne']
  have hc := congrArg Prod.snd h
  simp only [Site.eval,Prod.snd_zero] at hc
  change z.2*(w.N*z.1+z.2+w.s*(1-t-w.N*v))+ -w.s^2*t=0 at hc
  rw [hw] at hc
  have hp : z=w.row v t y := by
    apply Prod.ext _ hw
    change z.1=w.s*w.line v t y
    unfold line;field_simp [w.pos.ne']
    apply mul_left_cancel₀ w.size.ne'
    linarith only [hc]
  rw [hp,w.move hy] at h
  have ha := congrArg Prod.fst h
  change -w.s^2*(y-1)*w.test v t y/w.N=0 at ha
  exact ⟨y,hy,hp,(mul_eq_zero.mp ((div_eq_zero_iff.mp ha).resolve_right w.pos.ne')).imp_left
    fun h=>sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ w.size.ne')))⟩
end Shore
end Chambers.Ascend.Dune
