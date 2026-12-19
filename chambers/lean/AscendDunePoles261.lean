import AscendDuneGlass261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open FourCycles.Confinement (slope det_eq)
open Bautin (model)
variable {c : Params} {z : Plane} {t y : ℝ}
namespace Sun
variable (h : Sun c)
include h
theorem g_pos : 0<Bautin.Sky.g c := div_pos h.pos (by linarith only [h.left])
theorem upper (hf : Bautin.Sky.Pure (model c)) : Bautin.Sky.Upper c :=
  ⟨h.left,h.right,h.g_pos,h.down,fun _ hv _ => hf.boundary hv⟩
theorem infinity : ¬badInfinity (model c) := by
  rintro ⟨⟨x,y⟩,hv,he,hyp⟩
  by_cases hy : y=0
  · subst y
    have hx : x≠0 := fun hh => hv (by simp [hh])
    have hq := h.left.ne'
    rcases hyp with hh|hh
    · simpa [hom,model,hx,hq] using congrArg Prod.fst hh
    have hr : turn (model c) (x,0)=c.k*x^3 := by simp [turn,model,Params.k];ring
    exact mul_ne_zero (sub_pos.mpr h.right).ne' (pow_ne_zero _ hx) (hr.symm.trans hh)
  have hr : c.k*x^2-x*y-c.C*y^2=0 := by
    apply mul_left_cancel₀ hy
    simp [ang,hom,model] at he
    unfold Params.k
    linarith only [he]
  have hx : x≠0 := by
    intro hh
    simp [hh,hy,h.down.ne] at hr
  rcases hyp with hh|hh
  · simpa [hom,model,hx,hy] using congrArg Prod.snd hh
  have hid : turn (model c) (x,y)=3*x*(c.k*x^2-x*y-c.C*y^2)-(x^2+y^2)*(2*c.k*x-y) := by
    simp [turn,model,Params.k]
    ring
  rw [hid,hr,mul_zero,zero_sub,neg_eq_zero,mul_eq_zero] at hh
  have ht : 2*c.k*x-y=0 := hh.resolve_left (ne_of_gt (by positivity))
  have hd : (2*c.k*x-y)^2=(1+4*c.k*c.C)*y^2 := by linear_combination 4*c.k*hr
  rw [ht,zero_pow (by decide)] at hd
  exact (mul_pos h.gap (sq_pos_of_ne_zero hy)).ne hd
end Sun

theorem station (h : Sun c) (he : c.field.eval m=0) :
    m.2≠0 ∧ m.1=c.xNull m.2 ∧ c.R m.2=0 ∧ c.field.det m= -m.2*slope c m.2 ∧
      c.field.trace m=c.h m.2 := by
  have h₀ := congrArg Prod.snd he
  rw [c.field_eval] at h₀
  change m.1*m.2+c.A/(1+2*c.q)=0 at h₀
  have hv : m.2≠0 := by
    intro hh
    rw [hh,mul_zero,zero_add] at h₀
    exact h.g_pos.ne' h₀
  have ha : m.1=c.xNull m.2 := by
    rw [c.xNull_eq,eq_div_iff hv]
    simp only [Params.t,div_eq_mul_inv] at *
    linarith
  refine ⟨hv,ha,?_⟩
  have hb : m=(c.xNull m.2,m.2) := Prod.ext ha rfl
  rw [hb,c.field_nullcline hv] at he
  exact ⟨congrArg Prod.fst he,by rw [hb,det_eq c hv],by rw [hb,c.trace_nullcline hv h.range.2.2.2]⟩


open FourCycles One.Stable Confinement
open scoped ContDiff

theorem reg (ht : t≠0) : AnalyticAt ℝ c.R t := by
  apply ContDiffAt.analyticAt
  rw [show c.R=fun t=> c.q*(-c.A*c.t/t)^2+(1-c.A+t)*(-c.A*c.t/t)+c.C*t^2+c.e*t+c.j by
    funext t;rw [Params.R,Params.xNull_eq]]
  fun_prop

theorem fall (h : Pure (model c)) (hy : 0<y) (ht : y<t) (hv : c.R y≤0) : c.R t<0 := by
  by_contra! hn
  obtain ⟨r,hr,he,hd⟩ := find_cross true ht (fun r hr=>reg (c:=c) (hy.trans_le hr.1).ne') ⟨hv,hn⟩
  have hp := hy.trans_le hr.1
  have hz := h (c.xNull r,r) (by rw [←evalu,c.field_nullcline hp.ne',he];rfl)
  rw [←field_det,model_field,det_eq c hp.ne'] at hz
  change 0≤deriv c.R r at hd
  rw [(slope_deriv c hp.ne').deriv] at hd
  exact hz.not_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) hd)

theorem rise (h : Pure (model c)) (hy : t<0) (ht : y<t) (hv : 0≤c.R y) : 0<c.R t := by
  by_contra! hn
  obtain ⟨r,hr,he,hd⟩ := find_cross false ht (fun r hr=>reg (c:=c) (hr.2.trans_lt hy).ne) ⟨hv,hn⟩
  have hp := hr.2.trans_lt hy
  have hz := h (c.xNull r,r) (by rw [←evalu,c.field_nullcline hp.ne,he];rfl)
  rw [←field_det,model_field,det_eq c hp.ne] at hz
  change deriv c.R r≤0 at hd
  rw [(slope_deriv c hp.ne).deriv] at hd
  exact hz.not_ge (mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hp.le) hd)

theorem Sun.upper_eq (h : Sun c) (hp : Pure (model c)) (ha : 0<m.2) (hb : c.field.eval m=0)
    (hc : 0<z.2) (hd : c.field.eval z=0) : z=m := by
  obtain ⟨_,hm,hh,_⟩ := station h hb
  obtain ⟨_,hz,ht,_⟩ := station h hd
  rcases lt_trichotomy z.2 m.2 with he|he|he
  · exact ((fall hp hc he ht.le).ne hh).elim
  · exact Prod.ext (hz.trans ((congrArg c.xNull he).trans hm.symm)) he
  exact ((fall hp ha he hh.le).ne ht).elim

theorem Glass.alpha (h : Glass n c m z) :
    (0<c.field.trace m → c.α<0) ∧ (c.field.trace m<0 → 0<c.α) := by
  obtain ⟨_,_,hm,_,hh⟩ := station h.toSun h.zero
  rw [hh,Params.h,Params.α]
  have hu := add_pos zero_lt_one h.up
  have ha := add_pos zero_lt_one h.pos
  constructor
  · intro hv
    have he := sub_pos.mp (pos_of_mul_pos_left ((div_pos_iff_of_pos_right h.up).mp hv) hu.le)
    have ht : 0<c.R c.A := lt_of_not_ge fun hn=>(fall h.pure h.pos he hn).ne hm
    exact div_neg_of_neg_of_pos (neg_neg_of_pos ht) ha
  intro hv
  have he : m.2<c.A := sub_neg.mp (neg_of_mul_neg_left (by linarith only [(div_lt_iff₀ h.up).mp hv]) hu.le)
  exact div_pos (neg_pos.mpr (fall h.pure h.up he hm.le)) ha

theorem Glass.beta (h : Glass n c m z) :
    (0<c.field.trace z → c.β<0) ∧ (c.field.trace z<0 → 0<c.β) := by
  obtain ⟨_,_,hm,_,hh⟩ := station h.toSun h.other
  rw [hh,Params.h,Params.β,show (z.2-c.A)*(1+z.2)/z.2=(z.2-c.A)/z.2*(1+z.2) by ring]
  have hu := div_pos_of_neg_of_neg (sub_neg.mpr (h.low.trans h.pos)) h.low
  have ha := add_pos zero_lt_one h.pos
  constructor
  · intro hv
    have he : -1<z.2 := by linarith only [pos_of_mul_pos_right hv hu.le]
    have ht : c.R (-1)<0 := lt_of_not_ge fun hn=>(rise h.pure h.low he hn).ne' hm
    exact div_neg_of_neg_of_pos ht ha
  intro hv
  have he : z.2< -1 := by linarith only [neg_of_mul_neg_right hv hu.le]
  exact div_pos (rise h.pure (by norm_num) he hm.ge) ha
end Chambers.Ascend.Dune
