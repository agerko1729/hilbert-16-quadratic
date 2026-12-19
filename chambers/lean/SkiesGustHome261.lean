import SkiesGustAcquires261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Gust
open Chambers.Affine Trine Wave
variable {p C d s u:ℝ} {x y:Box} {w z:Data} {f:Coeff}
def home (p a b:ℝ):Box:=(a,b,a+b+2-1/k p)
def apt (p d:ℝ) (x:Box):=1<p*Wave.b x ∧ d*Wave.L p x<0 ∧ 0≤d*(Wave.t p x-1)
theorem home_good {a b:ℝ} (hp:0<p) (hb:0<b) (ha:b<a):Base p (home p a b):=by
  have hi:1<k p:=lt_add_of_pos_left _ hp
  refine ⟨hp,hb,ha,?_⟩
  change 1<a+b+2-1/k p
  linarith only [hb,ha,one_div_lt_one_div_of_lt zero_lt_one hi]
theorem home_time {a b:ℝ} (hp:0<p):Wave.t p (home p a b)=1:=by
  unfold t home T Wave.a Wave.b Wave.c k r;dsimp;field_simp;ring
theorem eq_south (hc:0<C):test (data p C x)<0↔1<p*Wave.b x:=by
  have he:test (data p C x)=C*(1-p*Wave.b x):=by
    change k p*C-(k p-1)*(C+C*Wave.b x)=_;unfold k;ring
  rw [he,mul_neg_iff];simp only [hc,hc.not_gt,true_and,false_and,or_false,sub_neg]
theorem possible (hc:0<C) (hx:Base p x) (ha:apt p d x):Possible d (data p C x):=by
  apply small (hx.roots hc) ((eq_south hc).mpr ha.1) (hx.weak hc)
  · rw [coeff (hx.roots hc),hx.idL hc,mul_left_comm]
    exact mul_neg_of_pos_of_neg (mul_pos hc (span_pos (hx.roots hc))) ha.2.1
  rw [Echo.shear hx,mul_left_comm]
  exact mul_nonneg (mul_pos (sq_pos_of_pos hc) hx.rp).le ha.2.2
theorem climb (hx:Base p x) (hy:Base p y) (ha:Wave.a x=Wave.a y) (hb:Wave.b x=Wave.b y) (hc:Wave.c x≤Wave.c y)
    (hd:1<p*Wave.b x):(Wave.t p x≤Wave.t p y) ∧ (0<Wave.t p x→0≤Wave.L p x→Wave.L p x≤Wave.L p y):=by
  have hq:=hx.aligned
  have hr:=hy.aligned
  unfold T at hq hr
  rw [←ha,←hb] at hr
  have ht:Wave.t p x≤Wave.t p y:=by
    apply le_of_mul_le_mul_left _ hx.rp
    linarith only [hq,hr,mul_le_mul_of_nonneg_left hc hx.kp.le]
  refine ⟨ht,fun h₁ h₂=>?_⟩
  have hg:0<Echo.gain p x:=by
    apply pos_of_mul_pos_left _ (mul_pos hx.ap hx.gap).le
    rw [Echo.gain_eq hx];exact Echo.width hx h₁ h₂
  have hk:0≤k p*(Wave.a x+Wave.b x)-2:=by
    unfold k;linarith only [hd,mul_lt_mul_of_pos_left hx.outer hx.power,hx.ap,hx.gap]
  have hu:Wave.t p x/Wave.c x≤Wave.t p y/Wave.c y:=by
    rw [div_le_div_iff₀ hx.cp hy.cp]
    apply le_of_mul_le_mul_left _ hx.rp
    linarith only [congrArg (· * Wave.c y) hq,congrArg (· * Wave.c x) hr,mul_le_mul_of_nonneg_left hc hk]
  have he:Echo.gain p x=Echo.gain p y:=by unfold Echo.gain;rw [ha,hb]
  rw [Echo.lift hx,Echo.lift hy,←he,mul_add,mul_add,mul_one_div,mul_one_div]
  linarith only [mul_le_mul_of_nonneg_right ht hg.le,hu]
theorem time_grow (hx:Base p x) (hy:Base p y) (ha:Wave.a x=Wave.a y) (hb:Wave.b x=Wave.b y) (hc:Wave.t p x≤Wave.t p y):Wave.c x≤Wave.c y:=by
  have hq:=hx.aligned
  have hr:=hy.aligned
  unfold T at hq hr;rw [←ha,←hb] at hr
  apply le_of_mul_le_mul_left _ hx.kp
  linarith only [hq,hr,mul_le_mul_of_nonneg_left hc hx.rp.le]
def fairhome (p d A B:ℝ):=0<p∧1<p*B∧d*Wave.L p (home p A B)<0
theorem lower_to (hc:0<C) (hx:Base p x) (ha:apt p d x) (ht:0<Wave.t p x):
    fairhome p d (Wave.a x) (Wave.b x) ∧ (Holds d (data p C x) f↔Holds d (data p C (home p (Wave.a x) (Wave.b x))) f):=by
  let y:=home p (Wave.a x) (Wave.b x)
  let X:=fun u:ℝ=>(Wave.a x,Wave.b x,u)
  let F:=fun u=>data p C (X u)
  have hy:Base p y:=home_good hx.power hx.gap hx.outer
  have he:Wave.t p y=1:=home_time hx.power
  have hs (u:ℝ):Data.Smooth F u:=by constructor <;>unfold F data cut X Wave.a Wave.b Wave.c <;>fun_prop
  rcases mul_neg_iff.mp ha.2.1 with h|h
  · have hn:Wave.t p y≤Wave.t p x:=he.trans_le (sub_nonneg.mp (nonneg_of_mul_nonneg_right ha.2.2 h.1))
    have hh:=time_grow hy hx rfl rfl hn
    have hk (u:ℝ) (hu:u∈Icc (Wave.c y) (Wave.c x)):Base p (X u)∧apt p d (X u):=by
      have hz:Base p (X u):=⟨hx.power,hx.gap,hx.outer,hy.side.trans_le hu.1⟩
      have hg:1≤Wave.t p (X u):=he.symm.trans_le (climb hy hz rfl rfl hu.1 ha.1).1
      have hl:Wave.L p (X u)<0:=lt_of_not_ge fun he=>h.2.not_ge (he.trans ((climb hz hx rfl rfl hu.2 ha.1).2 (zero_lt_one.trans_le hg) he))
      exact ⟨hz,ha.1,mul_neg_of_pos_of_neg h.1 hl,mul_nonneg h.1.le (sub_nonneg.mpr hg)⟩
    exact ⟨⟨hx.power,ha.1,(hk _ ⟨le_rfl,hh⟩).2.2.1⟩,
      (hold_path (F:=F) hh (fun u _=>hs u) (fun u hu=>possible hc (hk u hu).1 (hk u hu).2)).symm⟩
  have hn:Wave.t p x≤Wave.t p y:=(sub_nonpos.mp (nonpos_of_mul_nonneg_right ha.2.2 h.1)).trans_eq he.symm
  have hh:=time_grow hx hy rfl rfl hn
  have hk (u:ℝ) (hu:u∈Icc (Wave.c x) (Wave.c y)):Base p (X u)∧apt p d (X u):=by
    have hz:Base p (X u):=⟨hx.power,hx.gap,hx.outer,hx.side.trans_le hu.1⟩
    have hg:Wave.t p (X u)≤1:=(climb hz hy rfl rfl hu.2 ha.1).1.trans_eq he
    have hl:0<Wave.L p (X u):=h.2.trans_le ((climb hx hz rfl rfl hu.1 ha.1).2 ht h.2.le)
    exact ⟨hz,ha.1,mul_neg_of_neg_of_pos h.1 hl,mul_nonneg_of_nonpos_of_nonpos h.1.le (sub_nonpos.mpr hg)⟩
  exact ⟨⟨hx.power,ha.1,(hk _ ⟨hh,le_rfl⟩).2.2.1⟩,
    hold_path (F:=F) hh (fun u _=>hs u) (fun u hu=>possible hc (hk u hu).1 (hk u hu).2)⟩
end Chambers.Skies.Median.Coast.Gust