import FlankSigned261
open Set
noncomputable section
namespace Chambers.Flank
open Chambers.Affine
open Offset (Raw)
structure Well where
  p : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  g : ℝ
namespace Well
variable (v : Well) {t : ℝ}
def data : Binest.Data := ⟨-v.p,1,v.a,v.b,v.c⟩
def raw (t : ℝ) := flip v.g (v.data.chart (v.g*t))
def F (t : ℝ) := (v.raw t).make
def pole (x : ℝ) : Plane := (-v.g*x,x⁻¹)
def M := v.pole 1
def N := v.pole (-v.b)
def A := (1-2*v.p)*v.g
def T := v.p*v.g*(v.b+v.c-1-v.a)
def width := 4*(1+v.p)*v.p*v.a*v.b*v.c
structure Base : Prop where
  pos : 0<v.p
  unit : |v.g|=1
  polar : 0<v.A
  right : 1<v.a
  left : 0<v.b
  lower : v.b<v.c
theorem cord : turn v.g v.data.a=v.M ∧ turn v.g v.data.b=v.N ∧
    turn v.g v.data.x=v.pole v.a ∧ turn v.g v.data.y=v.pole (-v.c) := by
  simp [turn,data,pole,M,N,Binest.Data.a,Binest.Data.b,Binest.Data.x,Binest.Data.y,Chart.pt,
    div_eq_mul_inv]
theorem terms (hg : |v.g|=1) (t : ℝ) :
    v.raw t = ⟨-v.p,t,-v.p*v.a*v.b*v.c,v.T,v.data.E,v.data.J+v.g*t,v.g⟩ := by
  simp only [raw,flip,Binest.Data.chart,Binest.Data.C,Binest.Data.D,cancel hg,mul_one,T,data]
  congr 1;ring
theorem trace_at (hg : |v.g|=1) (t x : ℝ) : tr (v.F t) (v.pole x)=v.T+t/x-v.A*x := by
  rw [F,v.terms hg]
  simp [tr,Raw.make,pole,A,div_eq_mul_inv];ring
variable {v}
theorem Base.roots (h : v.Base) : v.data.Roots :=
  ⟨zero_lt_one,h.left,zero_lt_one.trans h.right,h.left.trans h.lower,
   mul_pos_of_neg_of_neg (neg_neg_of_pos h.pos) (sub_neg.mpr h.right),
   mul_pos_of_neg_of_neg (neg_neg_of_pos h.pos) (sub_neg.mpr h.lower)⟩

theorem Base.list (h : v.Base) {z : Plane} (hz : vel (v.F t) z=0) :
    z=v.M ∨ z=v.pole v.a ∨ z=v.N ∨ z=v.pole (-v.c) := by
  have he := zero h.unit hz
  rw [raw,twice h.unit] at he
  have he := v.data.all h.roots he
  obtain ⟨a,b,x,y⟩ := v.cord
  rw [←redo h.unit z,←a,←b,←x,←y]
  rcases he with e|e|e|e <;> simp only [e,true_or,or_true]

theorem Base.small (h : v.Base) {z : Plane} (hz : vel (v.F t) z=0) (hy : z.2∈Ioo 0 1) :
    z=v.pole v.a := by
  rcases h.list hz with e|e|e|e
  · simp [e,M,pole] at hy
  · exact e
  · exact ((inv_lt_zero.mpr (neg_neg_of_pos h.left)).not_gt (by rw [e] at hy;exact hy.1)).elim
  exact ((inv_lt_zero.mpr (neg_neg_of_pos (h.left.trans h.lower))).not_gt (by rw [e] at hy;exact hy.1)).elim
end Well
end Chambers.Flank