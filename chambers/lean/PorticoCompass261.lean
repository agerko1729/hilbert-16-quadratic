import PorticoEmber261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Compass
variable {M N:Matrix2} {u:Offset.Raw} {m:Plane} {s:ℝ}
def rate (f:Coeff) (v:Plane):=tr f v-tr f 0
def length (f:Coeff) (v:Plane):=2*‖hom f v 0‖+rate f v
def basis (f:Coeff) (A:Matrix2):Matrix2:=((length f A.1)⁻¹ • A.1,A.2)
def read (f:Coeff) (A:Matrix2):Coeff:=change (inv (basis f A)) 0 f
def Bearing (f:Coeff) (A:Matrix2):Prop:=‖A.1‖=1 ∧ ‖A.2‖=1 ∧ 0≤determinant A ∧ 0≤rate f A.1 ∧
    hom f A.1 0= -‖hom f A.1 0‖ • A.1 ∧ hom f A.2 0=‖hom f A.2 0‖ • A.1
lemma Bearing.ne (h:Bearing f M):M.1≠0 ∧ M.2≠0:=by
  constructor
  · exact norm_ne_zero_iff.mp (h.1.trans_ne one_ne_zero)
  exact norm_ne_zero_iff.mp (h.2.1.trans_ne one_ne_zero)
lemma Bearing.regular (h:Bearing f M) (hf:LeadingRegular f):0<length f M.1 ∧ 0<determinant (basis f M):=by
  have hu:=norm_pos_iff.mpr (hf _ h.ne.1)
  have hv:=norm_pos_iff.mpr (hf _ h.ne.2)
  have hl:0<length f M.1:=add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hu) h.2.2.2.1
  have hd:0<determinant M:=by
    refine lt_of_le_of_ne h.2.2.1 ?_
    intro he
    obtain ⟨t,ht⟩:=Sector.parallel h.ne.1 he.symm
    have h₀:hom f M.2 0=t^2 • hom f M.1 0:=by rw [ht,Axes.hom_scale]
    nth_rw 1 [h.2.2.2.2.2] at h₀
    rw [h.2.2.2.2.1,smul_smul] at h₀
    have hb:‖hom f M.2 0‖=t^2 * -‖hom f M.1 0‖:=smul_left_injective ℝ h.ne.1 h₀
    linarith only [hb,hv,mul_nonneg (sq_nonneg t) hu.le]
  refine ⟨hl,?_⟩
  change 0<wedge (_ • M.1) M.2
  rw [wedge_scale₁];exact mul_pos (inv_pos.mpr hl) hd
lemma Bearing.cont (h:Bearing f M) (hf:LeadingRegular f):ContinuousAt (uncurry read) (f,M):=by
  obtain ⟨ht,hd⟩:=h.regular hf
  have ha:ContinuousAt (fun p:Coeff×Matrix2=>length p.1 p.2.1) (f,M):=by unfold length hom rate tr;fun_prop
  have hb:ContinuousAt (uncurry basis) (f,M):=((ha.inv₀ ht.ne').smul continuousAt_snd.fst).prodMk continuousAt_snd.snd
  have hi:ContinuousAt inv (basis f M):=by
    have hh:=hd.ne';unfold inv adj determinant wedge at *;fun_prop (disch:=assumption)
  exact change_contAt (hi.comp (f:=uncurry basis) (x:=(f,M)) hb) continuousAt_const continuousAt_fst (det_inv_pos hd).ne'
lemma closed:IsClosed {p:Coeff×Matrix2|Bearing p.1 p.2}:=by
  unfold Bearing rate determinant wedge hom tr
  repeat' apply IsClosed.inter
  all_goals first | apply isClosed_eq <;> fun_prop | apply isClosed_le (α:=ℝ) <;> fun_prop
lemma rate_push (h:Pushes M m g f):rate f (act M v)=rate g v:=by
  have hi:rate f (act M v)=tr f (act M v+m)-tr f (act M 0+m):=by rw [act_zero];simp [rate,tr];ring
  rw [hi,(h.eigenvalues v).1,(h.eigenvalues 0).1];rfl
lemma rate_scale:rate f (s • p)=s*rate f p:=by simp [rate,tr];ring
end Compass
end Chambers.Portico
