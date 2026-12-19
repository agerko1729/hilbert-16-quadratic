import SkiesAshCover261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Ash
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

namespace March
variable {a:ℝ}

def span (p:Params) (a:ℝ):=p.k*a-1-p.q
def boost (p:Params) (a:ℝ):=(1+2*p.q)*(1+a)-5
def top (p:Params):=p.k/p.q
def F (p:Params) (a:ℝ):=(1+p.k+p.k*a-boost p a/a)/((1+a)*span p a)
def B (p:Params) (a:ℝ):=p.β*Real.exp (∫x in p.A..a,F p (max x p.A))
def D (p:Params) (a:ℝ):=(p.k-p.q*a)*B p a/(p.k*(1+a)^2)
def C (p:Params) (a:ℝ):=D p a+p.C-p.θ
def loss (p:Params) (a:ℝ):=B p a*boost p a/(a*(1+a)^2*span p a)
theorem room (h:Bank p) (ha:p.A≤a):0<span p a:=by
  exact h.broad.trans_le (sub_le_sub_right (sub_le_sub_right (mul_le_mul_of_nonneg_left ha h.k_pos.le) 1) p.q)
theorem good (h:Bank p) (ht:5<Focused.strength p) (ha:p.A≤a):0<boost p a:=
  sub_pos.mpr (ht.trans_le (mul_le_mul_of_nonneg_left (add_le_add_right ha 1) h.bank.le))
theorem gain (h:Bank p) (a:ℝ):0<B p a:=mul_pos h.away (Real.exp_pos _)
theorem paid (h:Bank p) (ht:5<Focused.strength p) (ha:p.A≤a):0<loss p a:=
  div_pos (mul_pos (gain h a) (good h ht ha)) (mul_pos (mul_pos (h.pos.trans_le ha)
    (sq_pos_of_pos (add_pos zero_lt_one (h.pos.trans_le ha)))) (room h ha))
theorem regular (h:Bank p):Continuous (fun x=>F p (max x p.A)):=by
  apply continuous_iff_continuousAt.mpr
  intro x
  have ha:0<max x p.A:=h.pos.trans_le (le_max_right ..)
  have hb:=room h (le_max_right x p.A)
  unfold F span boost at *
  fun_prop (disch:=positivity)
theorem speed (h:Bank p) (ha:p.A≤a):HasDerivAt (B p) (B p a*F p a) a:=by
  have hg:=regular h
  have he:=intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable p.A a)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  apply (he.exp.const_mul p.β).congr_deriv
  simp only [max_eq_left ha,B,mul_assoc]
theorem rate (h:Bank p) (ha:p.A≤a):HasDerivAt (D p) (-loss p a) a:=by
  have hb:=h.pos.trans_le ha
  have hk:=h.k_pos
  have hu:=room h ha
  have hn:p.k*(1+a)^2≠0:=by positivity
  apply (((((hasDerivAt_id a).const_mul p.q).const_sub p.k).fun_mul (speed h ha)).fun_div
    ((((hasDerivAt_id a).const_add 1).pow 2).const_mul p.k) hn).congr_deriv
  simp only [Pi.pow_apply,id_eq,F,loss]
  field_simp
  unfold boost span Params.k;ring
theorem C_D (h:Bank p) (ha:p.A≤a):HasDerivAt (C p) (-loss p a) a:=
  ((rate h ha).add_const p.C).sub_const p.θ
theorem wanes (h:Bank p) (ht:5<Focused.strength p):StrictAntiOn (C p) (Ici p.A):=by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (fun _ ha=>(C_D h ha).continuousAt.continuousWithinAt)
  intro a ha
  rw [(C_D h (interior_subset ha)).deriv];exact neg_neg_of_pos (paid h ht (interior_subset ha))
theorem first (p:Params):B p p.A=p.β:=by simp [B]
theorem origin (h:Bank p) (hg:grade p=0):C p p.A=p.C:=by
  rw [h.grade,score] at hg
  unfold C D;rw [first]
  have ha:=h.pos
  have hk:=h.k_pos
  field_simp;linarith only [hg]
theorem angle (h:Bank p) (ha:a<top p) (ht:0<a):0<D p a:=
  div_pos (mul_pos (by linarith only [(lt_div_iff₀ h.left).mp ha]) (gain h a))
    (mul_pos h.k_pos (sq_pos_of_pos (add_pos zero_lt_one ht)))
theorem finish (h:Bank p):D p (top p)=0:=by simp [D,top,mul_div_cancel₀ _ h.left.ne']
theorem interval (h:Clear v p):p.A<top p:=by
  have hu:=h.grade
  rw [h.tree.grade,score] at hu
  have hk:=mul_pos (mul_pos h.tree.k_pos (sq_pos_of_pos (add_pos zero_lt_one h.tree.pos))) h.bright.1
  apply (lt_div_iff₀ h.tree.left).mpr
  linarith only [neg_of_mul_neg_left (show (p.q*p.A-p.k)*p.β<0 by linarith only [hu,hk]) h.tree.away.le]
end March
end Chambers.Skies.Median.Haven.Ash