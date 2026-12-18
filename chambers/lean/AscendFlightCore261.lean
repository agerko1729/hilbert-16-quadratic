/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import AscendFlightTail261
import FourCycles.SaddleFlight

/-! Time spent below a fixed height on either physical wing. Separation
from the mark and a linear lower modulus on the restoring polynomial
suffice. A speed near zero is compensated by a bounded primitive. -/
open Set Filter FourCycles FourCycles.Excursion
open ChamberFlightTail (initial inc)
open scoped Topology
noncomputable section
namespace ChamberFlightCore
variable {s t δ a b u x y H M : ℝ} {F : ℝ → ℝ}

def surplus (t s a δ W : ℝ) := 4*t*δ*(W-a*s)/(s*(t+s)^2)

theorem rate {W : ℝ} (hs : 0<s) (ht : 0<t) (ha : δ*a≤1) (hw : 0≤δ*W)
    (h : s≤t → 2*t≤δ*W) :
    1/s ≤ 2/t+surplus t s a δ W := by
  have hp : 0<s*(t+s)^2 := by positivity
  have he : δ*a*s≤s := by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha hs.le
  rcases le_total s t with hl|hl
  · have hv : t ≤ δ*(W-a*s) := by linarith only [he,h hl,hl]
    have hq : (t+s)^2 ≤ 4*t^2 := by nlinarith only [hl,hs,ht]
    have hy : 1/s≤surplus t s a δ W := by
      unfold surplus
      rw [le_div_iff₀ hp,←mul_assoc,one_div_mul_cancel hs.ne',one_mul]
      linarith only [hq,mul_le_mul_of_nonneg_left hv ht.le]
    exact hy.trans (le_add_of_nonneg_left (by positivity))
  have hh : -s≤δ*(W-a*s) := by linarith only [hw,he]
  have hv : 4*t^2≤(t+s)^2 := by nlinarith only [hl,hs,ht]
  have hy : -1/t≤surplus t s a δ W := by
    unfold surplus
    rw [div_le_div_iff₀ ht hp]
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg t),mul_le_mul_of_nonneg_right hv hs.le]
  have hx := one_div_le_one_div_of_le ht hl
  linarith only [hx,hy,show 2/t+(-1/t)=1/t by ring]

private theorem sign (hc : ContinuousOn F (Ioo x y)) (hm : ∀ z∈Ioo x y, F z≠0) :
    ∃ δ : ℝ, (δ=1 ∨ δ= -1) ∧ ∀ z∈Ioo x y, δ*F z=|F z| := by
  by_cases h : ∀ z∈Ioo x y, 0≤F z
  · exact ⟨1,.inl rfl,fun z hz => by rw [one_mul,abs_of_nonneg (h z hz)]⟩
  push Not at h
  obtain ⟨z,hz,h₀⟩ := h
  refine ⟨-1,.inr rfl,fun w hw => ?_⟩
  have ha : F w<0 := by
    by_contra! hh
    obtain ⟨c,hc',hc''⟩ := isPreconnected_Ioo.intermediate_value hz hw hc
      (show 0∈Icc (F z) (F w) from ⟨h₀.le,hh⟩)
    exact hm c hc' hc''
  rw [neg_one_mul,abs_of_neg ha]

def credit (v : Leg 0 H a F) (t x : ℝ) := 4*t/(t+v.speed x)

private theorem piece (v : Leg 0 H a F) (h₀ : 0<v.speed 0) (h₁ : v.speed H=0)
    (ha : a=1 ∨ a= -1) (ht : 0<t) (hx : 0≤x) (hy : y≤H) (he : x≤y)
    (hc : ContinuousOn F (Ioo x y)) (hm : ∀ z∈Ioo x y, F z≠0)
    (h : ∀ z∈Ioo x y, v.speed z≤t → 2*t≤|F z|) :
    v.clock y-v.clock x≤(2/t)*(y-x)+4 := by
  obtain ⟨δ,hd,hs⟩ := sign hc hm
  have hn : δ*a≤1 := by rcases ha with rfl|rfl <;> rcases hd with rfl|rfl <;> norm_num
  have hh : Icc x y⊆Icc 0 H := Icc_subset_Icc hx hy
  have hp (z : ℝ) (he : z∈Icc x y) : 0≤v.speed z := by
    obtain ⟨a,b⟩:=hh he
    rcases a.eq_or_lt with rfl|a
    · exact h₀.le
    rcases b.eq_or_lt with rfl|b
    · rw [h₁]
    exact (v.pos z ⟨a,b⟩).le
  have hk (z : ℝ) (he : z∈Icc x y) : credit v t z∈Icc 0 4 := by
    have hh:=hp z he
    unfold credit
    exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  let f:=fun z => (2/t)*z+δ*credit v t z-v.clock z
  have hA : ContinuousOn (credit v t) (Icc x y) :=
    continuousOn_const.div (continuousOn_const.add (v.cont.mono hh))
      (fun z hz => (add_pos_of_pos_of_nonneg ht (hp z hz)).ne')
  have hF : ContinuousOn f (Icc x y) :=
    ((continuousOn_id.const_mul _).add (hA.const_mul _)).sub (v.ctime.mono hh)
  have h' : f x≤f y := by
    apply inc he hF
    intro z hz
    have hv : z∈Ioo 0 H := ⟨hx.trans_lt hz.1,hz.2.trans_le hy⟩
    have hV := v.pos z hv
    have hj : HasDerivAt (fun u => δ*credit v t u) (surplus t (v.speed z) a δ (F z)) z := by
      have h := (hasDerivAt_const z (4*t)).fun_div ((v.speed_deriv hv).const_add t) (by positivity)
      refine (h.const_mul δ).congr_deriv ?_
      unfold surplus;field_simp;ring
    have hg:=rate hV ht hn (by rw [hs z hz];positivity) (fun ha => by rw [hs z hz];exact h z hz ha)
    exact ⟨_,(((hasDerivAt_id' z).const_mul (2/t)).fun_add hj).fun_sub (v.time _ hv),by linarith only [hg]⟩
  have hX:=hk x (left_mem_Icc.mpr he)
  have hY:=hk y (right_mem_Icc.mpr he)
  unfold f at h'
  rcases hd with rfl|rfl <;> linarith only [h',hX.1,hX.2,hY.1,hY.2]

private theorem split (v : Leg 0 H a F) (h₀ : 0<v.speed 0) (h₁ : v.speed H=0)
    (ha : a=1 ∨ a= -1) (ht : 0<t) (hx : 0<x) (he : x≤H)
    (hc : ContinuousOn F (Ioo 0 x)) (hm : ∀ z∈Ioo 0 x, F z=0 → z=u)
    (h : ∀ z∈Ioo 0 x, v.speed z≤t → 2*t≤|F z|) :
    v.clock x-v.clock 0≤(2/t)*x+8 := by
  have lhs (A B : ℝ) (hA : 0≤A) (hB : B≤x) (hAB : A≤B) (hu : u∉Ioo A B) :
      v.clock B-v.clock A≤(2/t)*(B-A)+4 := by
    have hi : Ioo A B⊆Ioo 0 x := Ioo_subset_Ioo hA hB
    apply piece v h₀ h₁ ha ht hA (hB.trans he) hAB (hc.mono hi)
    · intro z hz heq
      exact hu ((hm _ (hi hz) heq) ▸ hz)
    exact fun z hz => h z (hi hz)
  by_cases hu : u∈Ioo 0 x
  · have hp:=lhs 0 u le_rfl hu.2.le hu.1.le (by simp)
    have hn:=lhs u x hu.1.le le_rfl hu.2.le (by simp)
    linarith only [hp,hn]
  linarith only [lhs 0 x le_rfl le_rfl hx.le hu]

theorem elapsed (d : Flight F) (hM : 0<M) (ht : 0<t)
    (hm : ∀ z∈Ioo 0 (min M d.h), F z=0 → z=u)
    (h : ∀ z∈Ioo 0 (min M d.h), d.p.speed z≤t ∨ d.n.speed z≤t → 2*t≤|F z|) :
    initial d M≤4*M/t+16 := by
  have ha := lt_min hM d.h_pos
  have hb := min_le_right M d.h
  have hc : ContinuousOn F (Ioo 0 (min M d.h)) :=
    d.continuous.mono (fun _ h => ⟨h.1,h.2.le.trans hb⟩)
  have hp:=split d.p d.p_pos d.p_rest (.inr rfl) ht ha hb hc hm (fun z hz hr => h z hz (.inl hr))
  have hn:=split d.n d.n_pos d.n_rest (.inl rfl) ht ha hb hc hm (fun z hz hr => h z hz (.inr hr))
  rw [d.p_zero,sub_zero] at hp
  rw [d.n_zero,sub_zero] at hn
  have hu:=mul_le_mul_of_nonneg_left (min_le_left M d.h) (show 0≤2/t by positivity)
  unfold initial ChamberFlightTail.elapsed
  linarith only [hp,hn,hu,show 2*(2/t*M)=4*M/t by ring]

open FourCycles.Saddle
variable {p : Params} {m : Plane} {r v : ℝ}

def stretch (p : Params) (m : Plane) (a : ℝ) := 1+p.A*p.t/(a*m.2)
def drop (p : Params) (a b v : ℝ) := (p.A+b)*(1+b)/(min a 1*v)
def cutoff (p : Params) (m : Plane) (a b r v : ℝ) :=
  r/(1+b+2*stretch p m a*drop p a b v)
def cap (p : Params) (m : Plane) (a b r v M : ℝ) :=
  4*M/cutoff p m a b r v+16

private theorem powers (hq : 0<p.q) (hk : p.q<1) (ha : 0<a) (h : y∈Icc a b) :
    min a 1≤S p y ∧ y≤(1+b)*S p y := by
  have hy:=ha.trans_le h.1
  have hb:=hy.trans_le h.2
  have hl : 0≤p.k := (sub_pos.mpr hk).le
  have hu : p.k≤1 := by unfold Params.k;linarith
  rcases le_total y 1 with h₁|h₁
  · have hs : y≤S p y := by
      simpa only [Real.rpow_one,S] using Real.rpow_le_rpow_of_exponent_ge hy h₁ hu
    exact ⟨(min_le_left _ _).trans (h.1.trans hs),by linarith only [hs,mul_pos hb (hy.trans_le hs)]⟩
  have hs : 1≤S p y := Real.one_le_rpow h₁ hl
  exact ⟨(min_le_right _ _).trans hs,by linarith only [h.2,hs,mul_le_mul_of_nonneg_left hs hb.le]⟩

private theorem vertical (hA : 0<p.A) (hq : 0<p.q) (hk : p.q<1) (ha : 0<a) (hv : 0<v)
    (hn : y≠p.A) (ht : y∈Icc a b) (he : v*|y-m.2| ≤ |p.R y|) :
    |y-m.2|≤drop p a b v*|W p y| := by
  have hy:=ha.trans_le ht.1
  have h₁:=hy.trans_le ht.2
  have hs:=(powers hq hk ha ht).1
  have hl:=lt_min ha zero_lt_one
  have hh : 0<1+y := by linarith
  have hu : |y-p.A|≤p.A+b := abs_le.mpr ⟨by linarith,by linarith only [ht.2,hA]⟩
  have hb : |y-p.A| *(1+y)≤(p.A+b)*(1+b) := mul_le_mul hu (by linarith only [ht.2]) hh.le (by positivity)
  have hw : |W p y| *(|y-p.A| *(1+y))=S p y*|p.R y| := by
    rw [W,abs_div,abs_mul,abs_neg,abs_of_pos (S_pos p hy),abs_mul,abs_of_pos hh,
      div_mul_cancel₀ _ (mul_ne_zero (abs_ne_zero.mpr (sub_ne_zero.mpr hn)) hh.ne')]
  have hq := mul_le_mul hs he (mul_nonneg hv.le (abs_nonneg _)) (S_pos p hy).le
  have h₀:=mul_le_mul_of_nonneg_left hb (abs_nonneg (W p y))
  unfold drop
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos hl hv)]
  linarith only [hq,h₀,hw]

theorem cutoff_pos (hA : 0<p.A) (hq : 0<p.q) (hy : 0<m.2)
    (ha : 0<a) (hb : 0<b) (hr : 0<r) (hv : 0<v) : 0<cutoff p m a b r v := by
  have ht : 0<p.t := by unfold Params.t;positivity
  have hl:=lt_min ha zero_lt_one
  unfold cutoff stretch drop
  positivity

private theorem gap (hA : 0<p.A) (hq : 0<p.q) (hk : p.q<1) (hm : 0<m.2) (he : p.field.eval m=0)
    (ha : 0<a) (hv : 0<v) (hn : y≠p.A) (ht : y∈Icc a b) (hR : v*|y-m.2|≤|p.R y|)
    (hw : s*y^2=S p y*|x*y+p.A*p.t|) (h₀ : 0≤s) :
    |x-m.1|+|y-m.2|≤(1+b)*s+stretch p m a*drop p a b v*|W p y| := by
  have hy:=ha.trans_le ht.1
  have hb:=hy.trans_le ht.2
  have hh : 0<p.t := by unfold Params.t;positivity
  have hsy:=S_pos p hy
  have hx:=congrArg Prod.snd he
  rw [p.field_eval] at hx
  change m.1*m.2+p.A*p.t=0 at hx
  have hx' : x-m.1=(x*y+p.A*p.t)/y+p.A*p.t/(y*m.2)*(y-m.2) := by
    field_simp
    linear_combination -y*hx
  have h₁ : |x*y+p.A*p.t|/y≤(1+b)*s := by
    rw [div_le_iff₀ hy]
    apply le_of_mul_le_mul_left _ hsy
    linarith only [hw,mul_le_mul_of_nonneg_right (powers hq hk ha ht).2 (mul_nonneg h₀ hy.le)]
  have h' : |x-m.1|≤(1+b)*s+(stretch p m a-1)*|y-m.2| := by
    rw [hx']
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_of_pos hy,abs_mul,abs_of_pos (show 0<p.A*p.t/(y*m.2) by positivity)]
    apply add_le_add h₁
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    unfold stretch;rw [add_sub_cancel_left]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos ha hm) (mul_le_mul_of_nonneg_right ht.1 hm.le)
  have ht' : 0<stretch p m a := by unfold stretch;positivity
  linarith only [h',mul_le_mul_of_nonneg_left (vertical hA hq hk ha hv hn ht hR) ht'.le]

variable {L : Loop p.field} {Y : ℝ → ℝ} {d : TwoArcs p L} {ε : ℝ}

private theorem at_time (w : d.Wing Y) (z : d.Arc ε) (hx : x∈Ioo 0 w.h) (hε : |ε|=1) :
    w.speed z x*(Y x)^2=S p (Y x)*|(L.z (w.time z x)).1*Y x+p.A*p.t| := by
  have h:=w.speed_pos z (w.middle x hx)
  have he:=w.y_time z (Ioo_subset_Icc_self hx)
  have hy:=d.pos (w.time z x)
  change 0<d.y (w.time z x) at hy
  rw [he] at hy
  rw [←abs_of_pos h,TwoArcs.Wing.speed,TwoArcs.v,abs_mul,hε,one_mul,abs_div,abs_mul,
    d.dy_eq,he,abs_of_pos (S_pos p hy),abs_of_pos (sq_pos_of_pos hy),
    div_mul_cancel₀ _ (pow_ne_zero _ hy.ne')]

theorem wing (hp : p.saddleRange) (w : d.Wing Y) (hq : 0<p.q) (hk : p.q<1)
    (hy : 0<m.2) (he : p.field.eval m=0) (ha : 0<a) (hb : 0<b) (hr : 0<r) (hv : 0<v)
    (hM : 0<M) (hband : ∀ y, 0<y → height p y≤M → y∈Icc a b)
    (hd : ∀ t, r≤|(L.z t).1-m.1|+|(L.z t).2-m.2|)
    (hR : ∀ x∈Ioo 0 (min M w.h), v*|Y x-m.2|≤|p.R (Y x)|) :
    initial (w.flight hp.2.2.2) M≤cap p m a b r v M := by
  have hA:=hp.1
  have hh : 0<p.t := by unfold Params.t;positivity
  have hu:=lt_min ha zero_lt_one
  have hg : 0<stretch p m a*drop p a b v := by unfold stretch drop;positivity
  let t:=cutoff p m a b r v
  have ht : 0<t := cutoff_pos hp.1 hq hy ha hb hr hv
  have ht' : t*(1+b+2*stretch p m a*drop p a b v)=r :=
    div_mul_cancel₀ _ (by linarith only [hg,hb])
  have ob {x : ℝ} (hx : x∈Ioo 0 (min M w.h)) : x∈Ioo 0 w.h := ⟨hx.1,hx.2.trans_le (min_le_right _ _)⟩
  have band {x : ℝ} (hx : x∈Ioo 0 (min M w.h)) : Y x∈Icc a b := by
    apply hband _ ((d.pos d.a).trans (w.middle x (ob hx)).1)
    rw [w.eq x ⟨hx.1,(ob hx).2.le⟩]
    exact hx.2.le.trans (min_le_left _ _)
  have ho {x ε : ℝ} (hx : x∈Ioo 0 (min M w.h)) (z : d.Arc ε) (hε : |ε|=1) (hs : w.speed z x≤t) :
      2*t≤|W p (Y x)| := by
    have h₀:=w.speed_pos z (w.middle x (ob hx))
    have h₁:=gap hp.1 hq hk hy he ha hv (w.diff ⟨hx.1,(ob hx).2.le⟩) (band hx) (hR x hx)
      (at_time w z (ob hx) hε) h₀.le
    have h₂:=hd (w.time z x)
    change r≤|(L.z (w.time z x)).1-m.1|+|d.y (w.time z x)-m.2| at h₂
    rw [w.y_time z (Ioo_subset_Icc_self (ob hx))] at h₂
    have h₃:=mul_le_mul_of_nonneg_left hs (show 0≤1+b by positivity)
    apply le_of_mul_le_mul_left _ hg
    linarith only [h₁,h₂,h₃,ht']
  refine elapsed (w.flight hp.2.2.2) (u :=height p m.2) hM ht ?_ ?_
  · intro x hx heq
    have hz:=vertical hp.1 hq hk ha hv (w.diff ⟨hx.1,(ob hx).2.le⟩) (band hx) (hR _ hx)
    change W p (Y x)=0 at heq
    rw [heq,abs_zero,mul_zero] at hz
    have hk:=sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))
    rw [←hk,w.eq x ⟨hx.1,(ob hx).2.le⟩]
  rintro x hx (h|h)
  · exact ho hx d.down (by norm_num) h
  exact ho hx d.up (by norm_num) h

theorem inner (hp : p.saddleRange) (d : TwoArcs p L) (hq : 0<p.q) (hk : p.q<1)
    (hy : 0<m.2) (he : p.field.eval m=0) (ha : 0<a) (hb : 0<b) (hr : 0<r) (hv : 0<v)
    (hM : 0<M) (hband : ∀ y, 0<y → height p y≤M → y∈Icc a b)
    (hd : ∀ t, r≤|(L.z t).1-m.1|+|(L.z t).2-m.2|)
    (hR : ∀ y∈Icc a p.A, v*|y-m.2|≤|p.R y|) :
    initial (d.paired hp).i M≤cap p m a b r v M := by
  apply wing hp (d.inner hp) hq hk hy he ha hb hr hv hM hband hd
  intro x hx
  have hs := (d.paired hp).left x ⟨hx.1,hx.2.le.trans (min_le_right _ _)⟩
  have hl:=hband _ hs.1 (hs.2.2.trans_le (hx.2.le.trans (min_le_left _ _)))
  exact hR _ ⟨hl.1,hs.2.1.le⟩

theorem outer (hp : p.saddleRange) (d : TwoArcs p L) (hq : 0<p.q) (hk : p.q<1)
    (hy : 0<m.2) (he : p.field.eval m=0) (ha : 0<a) (hb : 0<b) (hr : 0<r) (hv : 0<v)
    (hM : 0<M) (hband : ∀ y, 0<y → height p y≤M → y∈Icc a b)
    (hd : ∀ t, r≤|(L.z t).1-m.1|+|(L.z t).2-m.2|)
    (hR : ∀ y∈Icc p.A b, v*|y-m.2|≤|p.R y|) :
    initial (d.paired hp).e M≤cap p m a b r v M := by
  apply wing hp (d.outer hp) hq hk hy he ha hb hr hv hM hband hd
  intro x hx
  have hs := (d.paired hp).right x ⟨hx.1,hx.2.le.trans (min_le_right _ _)⟩
  have hl:=hband _ (hp.1.trans hs.1) (hs.2.trans_le (hx.2.le.trans (min_le_left _ _)))
  exact hR _ ⟨hs.1.le,hl.2⟩

end ChamberFlightCore
