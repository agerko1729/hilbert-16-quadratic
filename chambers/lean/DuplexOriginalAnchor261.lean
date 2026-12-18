import DuplexBridge261

/-! Rational simultaneous-Hopf fields at which the two wall
comparisons meet. The columns of each frame are the secant and
a positive multiple of the leading field on it. -/
open Set
noncomputable section
namespace Chambers.Twin.Anchor
open Chambers.Affine
open Branch
variable (b : Bool)
def data : Binest.Data := ⟨if b then -1/6 else -2/3,1,2,1,2⟩
def pivot := Duplex.canonical 1 (data b)

def v : ℝ := if b then 1/2 else 1
def h : ℝ := if b then 22/3 else -14/3
def c : ℝ := if b then -7/3 else 5/3
def model (d : ℝ) := Branch.P (v b) 1 2 (h b) d (c b)
def rail (d : ℝ) := (model b d).ride 1 (v b*1*d)

def pos : Plane := if b then (-1,1) else (1,1)
def raw : Offset.Raw := if b then ⟨-1/6,2/3,-2/3,0,0,3/2,1⟩ else ⟨-2/3,1/3,-8/3,0,0,3,-1⟩
def basis : Matrix2 := (pos b, if b then (-3,-2) else (-3,1))

theorem pole : (data b).q<0 := by cases b <;> norm_num [data]
theorem edge : (data b).P<0 ↔ b=false := by cases b <;> norm_num [Binest.Data.P,data]
theorem sig : 0<(data b).slope ↔ b=true := by cases b <;> norm_num [Binest.Data.slope,Binest.Data.P,data]

theorem band : (data b).Band (data b).right := by
  open Binest.Data in
  apply aligned _ (by simp [rise,fall,data])
  refine ⟨⟨by norm_num [data],by norm_num [data],by norm_num [data],by norm_num [data],?_,?_⟩,.inl ⟨pole b,?_⟩,?_⟩
  all_goals cases b <;> norm_num [right,half,rise,fall,Binest.Data.P,C,data]

theorem real_form : pivot b=((raw b).make,pos b,-pos b) := by
  have hu : Duplex.point (data b) = (((data b).chart (data b).right).make,(-1,1),(1,-1)) := by
    simp [Duplex.point,Binest.marks,Binest.send,Binest.Data.a,Binest.Data.b,Chart.pt,data,Binest.Data.F]
  unfold pivot Duplex.canonical
  rw [one_mul,hu,Duplex.clockX_raw]
  open Binest.Data in
  cases b <;> norm_num [sig,chart,right,half,rise,fall,Binest.Data.P,C,D,E,J,data,raw,pos,Tests.X,Tests.right,Binest.Data.slope]

theorem pivot_mem : pivot b∈target :=
  (Duplex.join_points (band b) (band b) ⟨Iff.rfl,Iff.rfl⟩ one_ne_zero one_ne_zero).source_mem

theorem basis_pos : 0<determinant (basis b) := by cases b <;> norm_num [basis,pos,determinant,wedge]

theorem identify : Pushes (basis b) 0 (rail b 0).1 (raw b).make := by
  refine ⟨(basis_pos b).ne',?_⟩
  intro z
  simp only [ext_apply,pairH,smul_zero,add_zero]
  cases b <;> ext <;> simp [act,basis,pos,rail,model,Pair.ride,Pair.form,Branch.P,raw,v,h,c,hom,Offset.Raw.make] <;> ring

theorem connection : JoinedIn target (rail b 0) (pivot b) := by
  have hm := pivot_mem b
  rw [real_form] at hm ⊢
  change TraceWall.Wall (raw b).make (pos b) (-pos b) 1 1 at hm
  have hs := hm.path (identify b).inverse (det_inv_pos (basis_pos b))
  have h₁ : pos b=act (basis b) (1,0) := by simp [basis,act]
  have h₂ : -pos b=act (basis b) (-1,0) := by ext <;> simp [basis,act]
  have hx (i : ℝ) : act (inv (basis b)) (act (basis b) (i,0))=(i,0) := inv_act _ _ (basis_pos b).ne'
  have hp : act (inv (basis b)) (pos b)=(1,0) := by rw [h₁,hx]
  have hq : act (inv (basis b)) (-pos b)=(-1,0) := by rw [h₂,hx]
  rw [hp,hq,act_zero,neg_zero,add_zero,add_zero] at hs
  exact hs.symm
end Chambers.Twin.Anchor