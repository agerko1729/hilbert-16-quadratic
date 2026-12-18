import RichCompare261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Rich
open Chambers.Affine
open Glide (K c ell)
variable (P : Base) (r t : ℝ)
def m := (P.d-r)/2
def w := P.b+r^2-P.d*r
def u := 1-P.a+w P r
def L := 1-P.a+2*r^2-P.d*r
def cap := 1+r^2-L P r
def pressure := r*(L P r-2*w P r)-P.d*(1+r^2)
def surplus := u P r-(m P r)^2
def R := P.a*r^2-P.h*r+P.b
def D := P.h^2-4*P.a*P.b
def advance := P-t • E P
theorem coordinates : (advance P t).a=P.a+2*t ∧ (advance P t).b=P.b-t ∧
    (advance P t).h=P.h+3*t*X P ∧ (advance P t).d=P.d := by
  simp [advance,E,Base.a,Base.b,Base.h,Base.d];constructor <;>ring
theorem X_const : X (advance P t)=X P := by
  obtain ⟨ha,hb,hh,hd⟩:=coordinates P t
  simp only [X,K,ha,hb,hd]
  ring
theorem E_const : E (advance P t)=E P := by rw [E,X_const];rfl
theorem add (s:ℝ) : advance (advance P t) s=advance P (t+s) := by
  rw [advance,E_const,advance,advance,add_smul];abel
theorem cubic : (advance P t).cubic r=P.cubic r-3*t*(r-X P) := by
  obtain ⟨ha,hb,hh,hd⟩:=coordinates P t
  simp only [Base.cubic,ha,hb,hh,hd];ring
theorem X_eq (hd:P.d≠0) : P.d*X P=K P := mul_div_cancel₀ _ hd
theorem first (hd:P.d≠0) : (advance P t).first=P.first-t*P.d*(1+3*(X P)^2) := by
  obtain ⟨ha,hb,hh,he⟩:=coordinates P t
  simp only [ell,K,c,ha,hb,hh,he]
  have hv:=X_eq P hd
  unfold K at hv
  linear_combination 3*t*X P*hv
theorem timer : R (advance P t) (X (advance P t))=R P (X P)-t*(1+(X P)^2) := by
  obtain ⟨ha,hb,hh,he⟩:=coordinates P t
  simp only [R,X_const,ha,hb,hh];ring
theorem split (hr : P.cubic r=0) : P.cubic t=(t-r)*((t-m P r)^2+surplus P r) := by
  unfold Base.cubic at hr ⊢
  unfold surplus m u w
  linear_combination hr
theorem derivative : (r-m P r)^2+surplus P r=L P r+w P r := by unfold surplus m u w L;ring
theorem jump (hr : P.cubic r=0) (he : pressure P r=0) : P.first=P.d*cap P r := by
  rw [ell]
  unfold Base.cubic at hr
  unfold pressure L w at he
  unfold cap L K c
  linear_combination -(P.a+2*P.b-1)*hr-(1-P.a+P.b+r^2-P.d*r)*he
end Chambers.Sct.Rich