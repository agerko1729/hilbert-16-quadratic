import SkiesGustHome261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Gust
open Chambers.Affine Trine Wave
variable {p C d s u:ℝ} {x y:Box} {w z:Data} {f:Coeff}
variable {a b q:ℝ}
theorem home_value (hp:0<p) (hb:0<b) (ha:b<a):Wave.L p (home p a b)=p-1/a-1/b-1+1/(a+b+2-1/k p):=by
  rw [Echo.lift (home_good hp hb ha),home_time hp,one_mul]
  unfold Echo.gain home Wave.a Wave.b Wave.c;dsimp;ring
theorem ordered (hp:0<p) (hb:0<b) (ha:b<a) (hq:p≤q):Wave.L p (home p a b)≤Wave.L q (home q a b):=by
  have hv:=hp.trans_le hq
  let u:=Wave.c (home p a b)
  let v:=Wave.c (home q a b)
  have h₁:1<u:=(home_good hp hb ha).side
  have h₂:1<v:=(home_good hv hb ha).side
  have hP:1<k p:=lt_add_of_pos_left _ hp
  have hQ:1<k q:=lt_add_of_pos_left _ hv
  have he:(v-u)*k p*k q=q-p:=by
    unfold v u home Wave.c;dsimp
    field_simp [ne_of_gt (zero_lt_one.trans hP),ne_of_gt (zero_lt_one.trans hQ)]
    unfold k;ring
  have hu:0<u:=zero_lt_one.trans h₁
  have hv':0<v:=zero_lt_one.trans h₂
  have hh:1≤(u*v)*(k p*k q):=one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁.le h₂.le)
    (one_le_mul_of_one_le_of_one_le hP.le hQ.le)
  have ht:1/u-1/v=(q-p)/(u*v*(k p*k q)):=by
    rw [←he];field_simp [ne_of_gt (zero_lt_one.trans hP),ne_of_gt (zero_lt_one.trans hQ)]
  have hi:1/u-1/v≤q-p:=ht.trans_le (div_le_self (sub_nonneg.mpr hq) hh)
  rw [home_value hp hb ha,home_value hv hb ha]
  change p-1/a-1/b-1+1/u≤q-1/a-1/b-1+1/v
  linarith only [hi]
def key (d a b:ℝ):=(if 0<d then 0 else 1)+1/a+1/b
theorem preferred (hb:0<b) (ha:b<a) (hd:d≠0):fairhome (key d a b) d a b:=by
  let p:=key d a b
  have hu:=one_div_pos.mpr (hb.trans ha)
  have hp:1/b<p:=by unfold p key;split_ifs <;>linarith only [hu]
  have hP:0<p:=(one_div_pos.mpr hb).trans hp
  have hh:=home_good hP hb ha
  have hj:1<a+b+2-1/k p:=hh.side
  refine ⟨hP,(div_lt_iff₀ hb).mp hp,?_⟩
  change d*Wave.L p (home p a b)<0
  rw [home_value hP hb ha]
  rcases hd.lt_or_gt with hd|hd
  · apply mul_neg_of_neg_of_pos hd
    have he:p=1+1/a+1/b:=by simp [p,key,hd.not_gt]
    linarith only [he,one_div_pos.mpr (zero_lt_one.trans hj)]
  apply mul_neg_of_pos_of_neg hd
  have he:p=1/a+1/b:=by simp [p,key,hd]
  linarith only [he,one_div_lt_one_div_of_lt zero_lt_one hj]
def level (C a b p:ℝ):=data p C (home p a b)
theorem good_home (hc:0<C) (ha:b<a) (hb:0<b) (hp:fairhome p d a b):Possible d (level C a b p):=
  possible hc (home_good hp.1 hb ha) ⟨hp.2.1,hp.2.2,by rw [home_time hp.1,sub_self,mul_zero]⟩
theorem switch (hc:0<C) (ha:b<a) (hb:0<b) (hp:fairhome p d a b) (hq:fairhome q d a b) (he:p≤q):
    Holds d (level C a b p) f↔Holds d (level C a b q) f:=by
  apply hold_path he
  · intro u hu
    have hk:0<u+1:=add_pos (hp.1.trans_le hu.1) zero_lt_one
    constructor <;>simp only [level,data,cut,home,Wave.a,Wave.b,Wave.c,k] <;>fun_prop (disch:=positivity)
  intro u hu
  apply good_home hc ha hb
  have ht:=hp.1.trans_le hu.1
  refine ⟨ht,hp.2.1.trans_le (mul_le_mul_of_nonneg_right hu.1 hb.le),?_⟩
  rcases le_total 0 d with hd|hd
  · exact (mul_le_mul_of_nonneg_left (ordered ht hb ha hu.2) hd).trans_lt hq.2.2
  exact (mul_le_mul_of_nonpos_left (ordered hp.1 hb ha hu.1) hd).trans_lt hp.2.2
def aligned (d C a b:ℝ):=level C a b (key d a b)
theorem localize (hc:0<C) (ha:b<a) (hb:0<b) (hp:fairhome p d a b):
    Holds d (level C a b p) f↔Holds d (aligned d C a b) f:=by
  have hq:=preferred hb ha (left_ne_zero_of_mul hp.2.2.ne)
  rcases le_total p (key d a b) with he|he
  · exact switch hc ha hb hp hq he
  exact (switch hc ha hb hq hp he).symm
end Chambers.Skies.Median.Coast.Gust