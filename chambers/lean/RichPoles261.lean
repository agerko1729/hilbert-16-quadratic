import RichArea261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Rich
open Chambers.Affine
def scale (P:Base) (j:ℝ) := (1-P.a)*j+P.h-P.d
def pole (P:Base) (j:ℝ) : Plane := (j/scale P j,1/scale P j)
def eigenRoot (P:Base) (z:ℝ) := (P.h+z*Real.sqrt (D P))/(2*P.a)
variable {P:Base} {r j z:ℝ} {p:Plane}
theorem R_axis (hr:P.cubic r=0) : R P r=(1+r^2)*w P r := by
  unfold Base.cubic at hr
  unfold R w
  linear_combination -r*hr
theorem factor (hj:R P j=0) : P.cubic j=(1+j^2)*scale P j := by
  unfold Base.cubic scale
  unfold R at hj
  linear_combination j*hj
theorem scale_live (hr:P.cubic r=0) (hs:0<surplus P r) (hw:0<w P r) (hj:R P j=0) :
    scale P j≠0 := by
  have h:=factor hj
  intro he
  rw [he,mul_zero,split P r j hr] at h
  have e:=sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (add_pos_of_nonneg_of_pos (sq_nonneg _) hs).ne')
  rw [e,R_axis hr] at hj
  exact (mul_pos (by positivity) hw).ne' hj
theorem pole_eq (hk:scale P j≠0) (hj:R P j=0) : vel P.W (pole P j)=0 := by
  rw [Glide.force]
  apply Prod.ext
  · change -(1/scale P j)*(1+(P.a-1)*(j/scale P j)-(P.h-P.d)*(1/scale P j))=0
    field_simp
    unfold scale
    ring
  change j/scale P j*(1-j/scale P j+P.d*(1/scale P j))-P.b*(1/scale P j)^2=0
  field_simp
  unfold scale
  unfold R at hj
  linear_combination -hj
theorem pole_off (hk:scale P j≠0) : (pole P j).2≠0 := one_div_ne_zero hk
theorem locate (hz:vel P.W p=0) (hn:p.2≠0) :
    ∃j,R P j=0 ∧ scale P j≠0 ∧ p=pole P j := by
  rw [Glide.force] at hz
  have h:=congrArg Prod.fst hz
  have k:=congrArg Prod.snd hz
  change -p.2*Glide.I P p=0 at h
  have hu:=(mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hn)
  change p.1*(1-p.1+P.d*p.2)-P.b*p.2^2=0 at k
  unfold Glide.I Glide.c at hu
  have eq : scale P (p.1/p.2)=1/p.2 := by
    unfold scale;field_simp;linear_combination -hu
  refine ⟨p.1/p.2,?_,eq.symm ▸ one_div_ne_zero hn,?_⟩
  · unfold R;field_simp;linear_combination p.1*hu-k
  unfold pole;rw [eq]
  apply Prod.ext <;>dsimp <;>field_simp
theorem root_value (ha:0<P.a) (hd:0≤D P) (hz:z^2=1) : R P (eigenRoot P z)=0 := by
  have e:=Real.sq_sqrt hd
  have t : (z*Real.sqrt (D P))^2=P.h^2-4*P.a*P.b := by rw [mul_pow,hz,one_mul,e];rfl
  unfold R eigenRoot
  field_simp
  linear_combination t
theorem product (ha:0<P.a) (hd:0≤D P) (x:ℝ) :
    R P x=P.a*(x-eigenRoot P 1)*(x-eigenRoot P (-1)) := by
  have e:=Real.sq_sqrt hd
  change (Real.sqrt (D P))^2=P.h^2-4*P.a*P.b at e
  unfold R eigenRoot
  field_simp
  linear_combination e
theorem root_cases (ha:0<P.a) (hd:0≤D P) (hj:R P j=0) : j=eigenRoot P 1 ∨ j=eigenRoot P (-1) := by
  rw [product ha hd,mul_assoc,mul_eq_zero] at hj
  simpa only [mul_eq_zero,sub_eq_zero] using hj.resolve_left ha.ne'
theorem Box.tilt (h:Box P r) (hj:R P j=0) : 0<r*(j-X P) := by
  have ht:=scale_live h.root h.surplus h.width hj
  obtain ⟨hu,hv⟩:=h.reverse (pole_eq ht hj) (pole_off ht)
  rw [trace,←X_eq P h.time.ne'] at hv
  let y:=(pole P j).2
  have e:(pole P j).1=j*y := by simp [y,pole,div_eq_mul_inv]
  rw [e] at hv
  have hw : 0<(P.d*y^2)*(r*(j-X P)) := by
    change r*y<0 at hu
    change P.d*(j*y)-P.d*X P*y<0 at hv
    convert mul_pos_of_neg_of_neg hu hv using 1 <;>ring
  exact pos_of_mul_pos_right hw (mul_nonneg h.time.le (sq_nonneg _))
theorem Box.ticks (h:Box P r) : 0<R P (X P) := by
  have hl:=h.tilt (root_value h.pos h.disc.le (z:=1) (by norm_num))
  have hu:=h.tilt (root_value h.pos h.disc.le (z:= -1) (by norm_num))
  have hh : 0<r^2*((X P-eigenRoot P 1)*(X P-eigenRoot P (-1))) := by
    convert mul_pos hl hu using 1 <;>ring
  rw [product h.pos h.disc.le,mul_assoc]
  exact mul_pos h.pos (pos_of_mul_pos_right hh (sq_nonneg _))
end Chambers.Sct.Rich