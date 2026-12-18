import BendQuartic261
open Set
noncomputable section
namespace Chambers.Flank.Channel
open Chambers.Affine
open Offset (Raw)
variable {p : Raw} {a z : ℝ}
theorem unpack (h : Channel p a z) : (pack p a).raw p.B=p := by
  let v := pack p a
  have hu : v.b+v.c=S p a := by dsimp [v,pack];ring
  have hv : v.b*v.c=P p a := by dsimp [v,pack];nlinarith only [h.diff]
  have hm : -v.p*v.a*v.b*v.c=p.C := by
    rw [mul_assoc,hv]
    simpa [v,pack] using h.product
  have ht : v.T=p.d := by
    unfold Well.T
    rw [hu]
    change -p.q*p.g*(S p a-1-a)=p.d
    rcases (unit_iff _).mp h.unit with he|he <;>have hs := h.sum <;>rw [he] at hs ⊢ <;>linarith only [hs]
  have hn : v.data.E=p.e := by
    change -v.p*((v.b+v.c)*1*v.a-(1+v.a)*v.b*v.c)=p.e
    rw [mul_assoc (1+v.a),hv,hu]
    change - -p.q*(S p a*1*a-(1+a)*P p a)=p.e
    linear_combination -h.coeff.2
  have hj : v.data.J+v.g*p.B=p.j := by
    change -v.p*(1*v.a+v.b*v.c-(1+v.a)*(v.b+v.c))+v.g*p.B=p.j
    rw [hu,hv]
    change - -p.q*(1*a+P p a-(1+a)*S p a)+p.g*p.B=p.j
    linear_combination -h.coeff.1
  change v.raw p.B=p
  rw [v.terms h.unit,hm,ht,hn,hj]
  simp [v,pack]

theorem narrow (h : Channel p a z) : p.B^2<(pack p a).width := by
  have hv := h.angular
  let v := pack p a
  have he : -v.p*v.a*v.b*v.c=p.C := by
    have ha := congrArg Raw.C h.unpack
    rw [Well.terms _ h.base.unit] at ha
    exact ha
  have hc : -v.p=p.q := neg_neg _
  rw [←he,←hc] at hv
  change p.B^2<4*(1+v.p)*v.p*v.a*v.b*v.c
  linarith only [hv]

theorem root_pack {v : Well} (h : v.Base) (t : ℝ) : pack (v.raw t) v.a = v := by
  have hs : S (v.raw t) v.a=v.b+v.c := by
    unfold S;rw [v.terms h.unit]
    have hp := h.pos.ne'
    rcases (unit_iff _).mp h.unit with he|he <;>simp [Well.T,he] <;>field_simp <;>ring
  have hp : P (v.raw t) v.a=v.b*v.c := by
    unfold P;rw [v.terms h.unit];dsimp
    field_simp [h.pos.ne',(zero_lt_one.trans h.right).ne']
  have hh : Q (v.raw t) v.a=v.c-v.b := by
    rw [Q,hs,hp,show (v.b+v.c)^2-4*(v.b*v.c)=(v.c-v.b)^2 by ring,Real.sqrt_sq (sub_nonneg.mpr h.lower.le)]
  unfold pack
  rw [hs,hh,v.terms h.unit,show (v.b+v.c-(v.c-v.b))/2=v.b by ring,
    show (v.b+v.c+(v.c-v.b))/2=v.c by ring]
  simp
end Chambers.Flank.Channel