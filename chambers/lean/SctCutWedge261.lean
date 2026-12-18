import SctCutSpace261

/-! A positive determinant on the moving rim has
    a strictly open replacement at its possible
    stationary vertex. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Chambers.Affine Wheel

def Acomp (x u : Plane) := u.1*x.1
def Bcomp (P : Base) (x u : Plane) :=
  u.1*(P.d*x.1-P.b*x.2)+u.2*(1+(P.a-1)*x.1-(P.h-P.d)*x.2)
def complete (P : Base) (x u : Plane) := 0<wedge u (vel P.W x) ∨
    0<u.1 ∧ 0<x.1 ∧ lo P*Acomp x u<Bcomp P x u ∧ Bcomp P x u<hi P*Acomp x u
def vertical (P : Base) (u : Plane) :=
  0<u.2 ∧ lo P*u.2<u.1 ∧ u.1<hi P*u.2
def corner (P : Base) (u : Plane) : Plane := (P.a*u.2,u.1-P.d*u.2)
theorem exact_wedge (P : Base) (x u : Plane) :
    wedge u (vel P.W x)=Acomp x u*(1-x.1)+Bcomp P x u*x.2 := by
  simp [wedge,Acomp,Bcomp,vel,hom,SecWeak.S,Base.W];ring

theorem open_complete : IsOpen {z : Base×Plane×Plane|complete z.1 z.2.1 z.2.2} := by
  have :=Base.contW;have:=cont_hi;have:=cont_lo
  have hw : Continuous (fun z : Base×Plane×Plane=>wedge z.2.2 (vel z.1.W z.2.1)) := by unfold vel hom wedge;fun_prop
  have hA : Continuous (fun z : Base×Plane×Plane=>Acomp z.2.1 z.2.2) := by unfold Acomp;fun_prop
  have hB : Continuous (fun z : Base×Plane×Plane=>Bcomp z.1 z.2.1 z.2.2) := by unfold Bcomp Base.a Base.b Base.d Base.h;fun_prop
  exact (isOpen_lt continuous_const hw).union ((isOpen_lt continuous_const continuous_snd.snd.fst).inter
    ((isOpen_lt continuous_const continuous_snd.fst.fst).inter ((isOpen_lt ((cont_lo.comp continuous_fst).mul hA) hB).inter
    (isOpen_lt hB ((cont_hi.comp continuous_fst).mul hA)))))

variable {P : Base} {x u : Plane}

theorem vertical.corner (h : vertical P u) (ha : 0<P.a) : complete P (1,0) (Cut.corner P u) := by
  right
  refine ⟨mul_pos ha h.1,zero_lt_one,?_,?_⟩ <;> unfold Acomp Bcomp Cut.corner
  · linarith only [mul_lt_mul_of_pos_left h.2.1 ha]
  linarith only [mul_lt_mul_of_pos_left h.2.2 ha]

theorem complete.pass (h : complete P x u) (hp : cone P x) :
    0<wedge u (vel P.W x) ∨ 0<u.1 ∧ x=(1,0) := by
  rcases h with h|⟨h₁,h₂,h₃,h₄⟩
  · exact .inl h
  rcases eq_or_ne x (1,0) with he|he
  · exact .inr ⟨h₁,he⟩
  have hu : 0<Acomp x u := mul_pos h₁ h₂
  have hh:=hp.strict he ((lt_div_iff₀ hu).mpr h₃) ((div_lt_iff₀ hu).mpr h₄)
  have hg : x.1*Acomp x u-Bcomp P x u*x.2<Acomp x u := by
    have h := mul_lt_mul_of_pos_right hh hu
    field_simp at h
    linarith only [h]
  left;rw [exact_wedge];linarith only [hg]

theorem spin_form (P : Base) (x : Plane) :
    spin P.W x=x.1^2*(1-x.1)+x.2*(P.d*x.1^2+x.2*(1+(P.a-1-P.b)*x.1-(P.h-P.d)*x.2)) := by
  unfold spin;rw [exact_wedge];unfold Acomp Bcomp;ring

theorem rotational {q : Plane} (h : q=(1,0)) (hd : 0<P.d) :
    ∀ᶠ z : Base×Plane in 𝓝 (P,q),0≤z.2.2 → z.2.1<1 → 0<spin z.1.W z.2 := by
  let b := fun z : Base×Plane=>z.1.d*z.2.1^2+z.2.2*(1+(z.1.a-1-z.1.b)*z.2.1-(z.1.h-z.1.d)*z.2.2)
  have hc : Continuous b := by unfold b Base.d Base.h Base.a Base.b;fun_prop
  have he : 0<b (P,q) := by simpa [b,h] using hd
  have ha : ∀ᶠ z : Base×Plane in 𝓝 (P,q),0<z.2.1 :=
    continuous_snd.fst.continuousAt.eventually_const_lt (show 0<q.1 by rw [h];norm_num)
  filter_upwards [ha,hc.continuousAt.eventually_const_lt he] with z hx hy hp hu
  rw [spin_form]
  exact add_pos_of_pos_of_nonneg (mul_pos (pow_pos hx _) (sub_pos.mpr hu)) (mul_nonneg hp hy.le)

theorem rising (h : SecWeak.Gap P.a P.b (-P.h)) (hp : x.2<0) {s : ℝ}
    (hv : vel P.W x=s • x) : 0<s := by
  have hx : x≠0 := fun e=>by simp [e] at hp
  have he := SecWeak.rad P.a P.b (-P.h) (-P.d) x 1
  change x.1*(vel P.W x).1+x.2*(vel P.W x).2=_ at he
  rw [hv] at he
  apply pos_of_mul_pos_left _ (sq_pos hx).le
  unfold Affine.sq
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at he
  linarith only [he,mul_pos (neg_pos.mpr hp) (h.pos hx)]

end Chambers.Sct.Cut