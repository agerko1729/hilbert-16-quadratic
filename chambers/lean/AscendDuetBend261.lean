import AscendDuetRidge261
import AscendDuetFollow261

/-! A sufficiently rapidly decaying positive pad strictly
    protects the opposite orbit in either direction toward
    the septic ordinate. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open Shelf (Site grade room)
variable {p : Params} {a b i u : ℝ}

def drift (p : Params) (i v : ℝ) : Base := (i,v,-(2*p.C*p.A+p.e)*i-p.A*v)

theorem gains (hp : LargerSide p) (ha : Place p a) (hb : 0≤b) (hu : 0<u)
    (hi : 0≤ i*curve p a) (he : i*b<room p a*u) :
    let v := param (ridge p a b)
    Gain v (drift v i (i*gradient p a+u)) := by
  let v := param (ridge p a b)
  let z := ridge_zone hp ha hb
  have h₁ := crest_slope hp ha hb
  change v.direction.A*gradient p a-v.direction.e=curve p a-b/(1+a) at h₁
  have h₂ : v.direction.A=room p a/(1+a) := Shelf.step v
  have ht := add_pos zero_lt_one ha.pos
  let w := i*gradient p a+u
  let K := v.direction.A*w-i*v.direction.e
  have hz : K=i*curve p a+(room p a*u-i*b)/(1+a) := by
    unfold K w
    rw [show v.direction.A*(i*gradient p a+u)-i*v.direction.e=
      i*(v.direction.A*gradient p a-v.direction.e)+v.direction.A*u by ring,h₁,h₂]
    ring
  have hs : 0<K := hz.symm ▸ add_pos_of_nonneg_of_pos hi (div_pos (sub_pos.mpr he) ht)
  have hv := Shelf.rate_eq z.toLargerSide z.flat.focus
  change (Bautin.Sky.Press.V v).2.2-grade v/(1+a)=-(2*v.C*a+v.e)*v.direction.A-a*v.direction.e at hv
  have hr : grade v=(p.q*a-p.k)*b := ridge_grade ha
  change i*v.direction.e<v.direction.A*w ∧
    v.direction.A*(-(2*v.C*a+v.e)*i-a*w)< i*(Bautin.Sky.Press.V v).2.2
  refine ⟨sub_pos.mp hs,?_⟩
  apply sub_pos.mp
  rw [show i*(Bautin.Sky.Press.V v).2.2-v.direction.A*(-(2*v.C*a+v.e)*i-a*w)=
    a*K+i*(grade v/(1+a)) by unfold K;linear_combination i*hv,hr]
  rcases le_total 0 i with hl|hl
  · exact add_pos_of_pos_of_nonneg (mul_pos ha.pos hs) (mul_nonneg hl
      (div_nonneg (mul_nonneg (sub_nonneg.mpr ha.lower.le) hb) ht.le))
  have hk : 0≤ -(i*p.k*(1+a)*b) :=
    neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hl (left_k hp).le) ht.le) hb)
  rw [hz,show a*(i*curve p a+(room p a*u-i*b)/(1+a))+i*((p.q*a-p.k)*b/(1+a))=
    a*(i*curve p a)+(a*(room p a*u)+(-(i*p.k*(1+a)*b)))/(1+a) by unfold Params.k;ring]
  exact add_pos_of_nonneg_of_pos (mul_nonneg ha.pos.le hi)
    (div_pos (add_pos_of_pos_of_nonneg (mul_pos ha.pos (mul_pos ha.room hu)) hk) ht)

theorem moves {A B : ℝ → ℝ} {t : ℝ} (hp : LargerSide p) (ha : Place p (A t)) (hb : 0≤B t)
    (hA : HasDerivAt A i t) (hB : HasDerivAt B (-u) t) (hu : 0<u)
    (hi : 0≤ i*curve p (A t)) (he : i*B t<room p (A t)*u) :
    Maintains (fun s=>ridge p (A s) (B s)) t := by
  let v := param (ridge p (A t) (B t))
  let E := fun s=>crest p (A s)-B s
  let d := drift v i (i*gradient p (A t)+u)
  have hE : HasDerivAt E d.2.1 t := by
    apply (((crest_D ha).comp t hA).fun_sub hB).congr_deriv
    unfold d drift;ring
  have hj : HasDerivAt (fun s=>Ascend.ceiling p (A s) (E s)+0) d.2.2 t := by
    apply (((hA.fun_mul ((hA.const_mul p.C).fun_add hE)).const_sub ((1+p.q)*p.t^2)).add_const _).congr_deriv
    simp only [d,drift,v,ridge,param,Shelf.form,E];ring
  exact ⟨d,hA.prodMk (hE.prodMk hj),gains hp ha hb hu hi he⟩

theorem ridge_cont {A B : ℝ → ℝ} {t : ℝ} (ha : Place p (A t)) (hA : ContinuousAt A t)
    (hB : ContinuousAt B t) : ContinuousAt (fun s=>ridge p (A s) (B s)) t :=
  continuousAt_const.prodMk (hA.prodMk ((((crest_D ha).continuousAt.comp hA).sub hB).prodMk continuousAt_const))

theorem ridge_signal (hp : LargerSide p) (ha : Place p a) (hb : 0<b) : Signal (ridge p a b) := by
  apply Or.inl
  apply rising (ridge_zone hp ha hb.le).flat.focus
  rw [ridge_grade ha];exact .inl (mul_pos (sub_pos.mpr ha.lower) hb)

end Chambers.Ascend.Duets
