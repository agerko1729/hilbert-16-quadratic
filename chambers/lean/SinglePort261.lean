import SingleMatched261
open Set
noncomputable section
namespace Chambers.Flank
open Chambers.Affine
open Offset (Raw)
variable {p : Raw} {m n : Plane}
structure Landing (p:Raw) (m n : Plane) : Prop where
  q : p.q<0
  gap : p.B^2+4*(1-p.q)*p.C<0
  top : vel p.make m=0
  bot : vel p.make n=0
  high : 0<m.2
  low : n.2<0
  dm : 0<det p.make m
  dn : 0<det p.make n
theorem Landing.pack (h : Landing p m n) (hh : |p.g|=1) (ht : m.2=1) :
    ∃w:Binest.Data,w.Roots ∧ w.A=1 ∧ flip p.g (w.chart (p.g*p.B))=p ∧
      turn p.g w.a=m ∧ turn p.g w.b=n := by
  let v := flip p.g p
  have he : v.make 6=1 := by change p.g*p.g=1;simpa using cancel hh 1
  have hj : p.C<0 := by
    have hx : 0<4*(1-p.q) := by linarith only [h.q]
    exact neg_of_mul_neg_right (by linarith only [h.gap,sq_nonneg p.B]) hx.le
  have ha : 0<det v.make (turn p.g m) := (sign_det hh _ _).symm ▸ h.dm
  have hb : 0<det v.make (turn p.g n) := (sign_det hh _ _).symm ▸ h.dn
  obtain ⟨w,hr,hw,hm,hn⟩ := Binest.pack_split (rectify v) he (mul_pos_of_neg_of_neg h.q hj)
    (zero hh h.top) (zero hh h.bot) h.high h.low ha hb
  have hv : w.chart (p.g*p.B)=v := by
    have h' := congrArg Binest.raw hw
    change Binest.raw (w.chart (p.g*p.B)).make = Binest.raw v.make at h'
    rwa [identity,identity] at h'
  have hu : w.a.2=1 := (congrArg Prod.snd hm).trans ht
  have hk : w.A=1 := by
    change (-1)/(-w.A)=1 at hu
    rw [div_eq_iff (neg_ne_zero.mpr hr.A.ne')] at hu
    linarith only [hu]
  exact ⟨w,hr,hk,(congrArg (flip p.g) hv).trans (twice hh _),
    (congrArg (turn p.g) hm).trans (redo hh _),(congrArg (turn p.g) hn).trans (redo hh _)⟩
theorem Landing.unit_well (h : Landing p m n) (hh : |p.g|=1) (ht : m.2=1) :
    ∃v:Well,v.Wide ∧ v.raw p.B=p ∧ v.M=m ∧ v.N=n := by
  obtain ⟨w,hr,hA,hp,hm,hn⟩ := Landing.pack h hh ht
  have hq : w.q=p.q := congrArg Raw.q hp
  let v : Well := ⟨-p.q,w.X,w.B,w.Y,p.g⟩
  have hd : v.data=w := by
    unfold Well.data v
    simp only [neg_neg,←hq,←hA]
  have he := hq.symm ▸ h.q
  have ha := sub_neg.mp (neg_of_mul_pos_right hr.L he.le)
  have hb := sub_neg.mp (neg_of_mul_pos_right hr.R he.le)
  rw [hA] at ha
  refine ⟨v,⟨neg_pos.mpr h.q,hh,ha,hr.B,hb⟩,?_,?_,?_⟩
  · rw [Well.raw,hd];exact hp
  · rw [←v.cord.1,hd];exact hm
  rw [←v.cord.2.1,hd];exact hn


theorem Landing.seed (h : Landing p m n) (hh : |p.g|=1) (ht : m.2=1) (hr : tr p.make m=0) :
    ∃v:Well,v.Wide ∧ v.seed^2<v.width ∧ v.F v.seed=p.make ∧ v.M=m ∧ v.N=n ∧ v.g=p.g := by
  obtain ⟨v,hv,he,hm,hn⟩ := h.unit_well hh ht
  have hg : v.g=p.g := by have hk := congrArg Raw.g he; rwa [v.terms hv.unit] at hk
  let t := p.B
  change v.raw t=p at he
  have he' : v.F t=p.make := congrArg Raw.make he
  have hj := h.gap
  rw [←he,v.terms hv.unit] at hj
  have hp : t^2<v.width := by unfold Well.width;dsimp only at hj;linarith only [hj]
  rw [←he',←hm,Well.M,v.trace_at hv.unit,div_one,mul_one] at hr
  have hz : v.seed=t := by unfold Well.seed;linarith only [hr]
  exact ⟨v,hv,hz.symm ▸ hp,hz.symm ▸ he',hm,hn,hg⟩
end Chambers.Flank