import WeakSingle261

/-! The counterclockwise secant family. The parameters d and h
are the negatives of the corresponding physical parameters,
so d>0 and ell>0 describe a weak attractor and negative
saddle trace. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecWeak
open Chambers.Node.Elliptic Chambers.Affine
variable {a b d h : ℝ}

def S (a b h d : ℝ) : Coeff := ![0,0,-1,0,1-a,d-h,0,1,0,-1,-d,-b]
def ell (a b h d : ℝ) := (a+3*b)*d-(a+2*b-1)*h
def Gap (a b h : ℝ) := 0<a ∧ h^2<4*a*b
def D (a b h : ℝ) (p : Plane) := a*p.1^2+h*p.1*p.2+b*p.2^2

theorem continuousS {X : Type*} [TopologicalSpace X] {a b h d : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hh : Continuous h) (hd : Continuous d) :
    Continuous (fun x => S (a x) (b x) (h x) (d x)) := by
  apply continuous_pi;intro i;fin_cases i <;> simp [S] <;> fun_prop

theorem origin (a b h d : ℝ) :
    vel (S a b h d) 0=0 ∧ tr (S a b h d) 0=0 ∧ det (S a b h d) 0=1 := by simp [S,vel,hom,tr,det]

theorem other (a b h d : ℝ) : vel (S a b h d) (1,0)=0 ∧ tr (S a b h d) (1,0)= -d ∧
    det (S a b h d) (1,0)= -a := by simp [S,vel,hom,tr,det];ring

theorem rad (a b h d : ℝ) (p : Plane) (w : ℝ) :
    radial (S a b h d) (p,w)= -p.2*D a b h p := by simp [S,radial,D,hom];ring

theorem rotor (a b h d : ℝ) : Wheel.Rotor (S a b h d) := by
  refine ⟨(origin ..).1,fun p hp => ?_⟩
  rw [show Wheel.initial (S a b h d) p=Affine.sq p by simp [Wheel.initial,jac,S,wedge,act,Affine.sq];ring]
  exact sq_pos hp

theorem Gap.bpos (hg : Gap a b h) : 0<b :=
  pos_of_mul_pos_right ((sq_nonneg h).trans_lt hg.2) (mul_nonneg (by norm_num) hg.1.le)

theorem Gap.pos (hg : Gap a b h) {p : Plane} (hp : p≠0) : 0 < D a b h p := by
  by_cases he : p.2=0
  · have hx : p.1≠0 := fun h => hp (Prod.ext h he)
    simpa [D,he] using mul_pos hg.1 (sq_pos_of_ne_zero hx)
  have h₁ := mul_lt_mul_of_pos_right hg.2 (sq_pos_of_ne_zero he)
  apply pos_of_mul_pos_right (a:=4*a) _ (mul_nonneg (by norm_num) hg.1.le)
  unfold D
  nlinarith only [h₁,sq_nonneg (2*a*p.1+h*p.2)]

theorem Gap.solve (hg : Gap a b h) {p : Plane} {w : ℝ} (hn : p≠0) (hz : hom (S a b h d) p w=0) :
    p=(w,0) := by
  have he := rad a b h d p w
  simp [radial,hz,(hg.pos hn).ne'] at he
  have hh : p.2=0 := by linarith only [he]
  have hx : p.1≠0 := fun h => hn (Prod.ext h hh)
  have hv := congrArg Prod.snd hz
  simp [S,hom,hh] at hv
  have hh' : p.1=w := by apply mul_left_cancel₀ hx;linear_combination -hv
  exact Prod.ext hh' hh

theorem Gap.leading (hg : Gap a b h) (d : ℝ) : LeadingRegular (S a b h d) :=
  fun _ hn hz => hn (hg.solve hn hz)

theorem Gap.sole (hg : Gap a b h) (d : ℝ) : Sole (S a b h d) := by
  refine ⟨(origin ..).1,(origin ..).2.2.symm ▸ zero_lt_one,fun _ hp hn => ?_⟩
  rw [hg.solve hn hp,(other ..).2.2];exact neg_neg_of_pos hg.1

theorem Gap.nodal (hg : Gap a b h) (d : ℝ) : leadingTag (S a b h d)=0 := by
  have h₁ : zeros (S a b h d)={0,(1,0)} := by
    ext p
    change vel _ p=0 ↔ p=0 ∨ p=(1,0)
    constructor
    · intro hp;by_cases hn : p=0
      · exact .inl hn
      exact .inr (hg.solve hn hp)
    rintro (rfl|rfl)
    · exact (origin ..).1
    exact (other ..).1
  have h₂ : Zeros.saddles (S a b h d)={(1,0)} := by
    ext p
    change vel _ p=0 ∧ det _ p<0 ↔ p=(1,0)
    constructor
    · rintro ⟨hp,hd⟩
      exact hg.solve (by rintro rfl;exact hd.not_gt (hg.sole _).2.1) hp
    rintro rfl;exact ⟨(other ..).1,(hg.sole _).2.2 _ (other ..).1 (by simp)⟩
  have he := (Zeros.index_sum (hg.leading d) (hg.sole d).simple).2
  rw [h₁,h₂,ncard_pair (Ne.symm (by simp)),ncard_singleton] at he
  omega

theorem Gap.weak (hg : Gap a b h) (hd : delta (S a b h d)<0) : Weak (S a b h d) :=
  ⟨hg.sole d,(origin ..).2.1,rotor ..,(infinity_regular_iff _).mpr ⟨hg.leading d,hd.ne⟩,
    hg.nodal d,ite_eq_right hd.not_gt⟩

theorem Gap.falls (hg : Gap a b h) (hd : 0<d) : falling (S a b h d) := by
  intro p hp hn;rw [hg.solve hn hp,(other ..).2.1];exact neg_neg_of_pos hd

open FourCycles.Focus.General (mode)
open FourCycles.Confinement (freq)

theorem modeS (a b h d : ℝ) : mode (field (S a b h d)) 0 =
    ⟨0,1-a,d-h,-1,-d,-b⟩ := by
  let F := field (S a b h d)
  have ht : freq F 0 = 1 := by simp [freq,F,field_det,(origin a b h d).2.2]
  have hr : FourCycles.Focus.General.R F 0 = 0 := by
    simp [FourCycles.Focus.General.R,F,field,S,FourCycles.Poly.dx]
  have hk : FourCycles.Focus.General.K F 0 = 1 := by
    rw [FourCycles.Focus.General.K,ht]
    simp [F,field,S,FourCycles.Poly.dx]
  change mode F 0 = _
  unfold mode
  simp only [FourCycles.Focus.General.poly,FourCycles.Focus.General.wave,FourCycles.Focus.General.back,
    FourCycles.Focus.General.frame,hr,hk]
  simp [FourCycles.Focus.General.original,F,field,S]
  ring

theorem first (a b h d : ℝ) : Hopf.first (S a b h d) 0= -ell a b h d := by
  rw [Hopf.first,modeS,FourCycles.Focus.General.D4_formula]
  unfold ell;dsimp only;ring

def Matched (a b h d : ℝ) := Gap a b h ∧ delta (S a b h d)<0 ∧ 0<d ∧ 0<ell a b h d

theorem Matched.available (h₀ : Matched a b h d) : Hopf.available (S a b h d) := by
  have he : Hopf.first (S a b h d) 0<0 := by rw [first];exact neg_neg_of_pos h₀.2.2.2
  exact clean_available ((h₀.1.weak h₀.2.1).matched he (h₀.1.falls h₀.2.2.1)) he

end Chambers.SecWeak
