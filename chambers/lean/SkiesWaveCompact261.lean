import SkiesWaveClear261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave
open Chambers.Affine Trine Wheel
open Jet.Patch (line line_zero holds)
variable {p C R:ℝ} {x y:Box}
theorem Base.cL (hx:Base p x):ContDiffAt ℝ 1 (L p) x:=by
  have he:=hx.vp.ne'
  have hv:ContDiff ℝ 1 V:=by unfold V a b c;fun_prop
  unfold L t S T a b c;fun_prop (disch:=assumption)
theorem Base.cs (hx:Base p x) (ht:L p x≤0):ContDiffAt ℝ 1 (size p) x:=by
  have he:=pow_ne_zero 2 (hx.np ht).ne'
  have hv:ContDiff ℝ 1 V:=by unfold V a b c;fun_prop
  have hs:=hx.cL
  unfold size;apply ContDiffAt.div hv.contDiffAt _ he
  unfold normL;fun_prop
theorem Range.near (hx:Range p x):∀ᶠ y in 𝓝 x,Range p y:=by
  have hv:Continuous (t p):=by unfold t T a b c;fun_prop
  have hw:Continuous (B p):=by unfold B a b;fun_prop
  filter_upwards [near_base hx.toBase,hv.continuousAt.eventually_const_lt hx.time,hw.continuousAt.eventually_const_lt hx.width]
    with y hy ht hb using ⟨hy,ht,hb⟩
def area (p C:ℝ):Set Box:={x|Range p x∧L p x<0∧Clear p C x}
structure Account (p:ℝ) (x y:Box):Prop where
  first:a x≤a y
  second:b y≤b x
  third:c x≤c y
  rate:L p y≤L p x
  speed:size p y≤size p x
def reached (p C:ℝ) (x:Box):Set Box:={y|JoinedIn (area p C) x y∧Account p x y}
theorem entered (h:x∈area p C):x∈reached p C x:=⟨JoinedIn.refl h,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩
theorem Range.bounds (h:Range p y) (ht:L p y≤0) (hs:size p y≤R):
    a y≤(p+p^2)*R*(p+τ p)^2 ∧ c y≤(p+p^2)*R*(p+τ p)^2:=by
  have hn:=h.np ht
  have hu:normL p y≤p+τ p:=by unfold normL;linarith only [mul_lt_mul_of_pos_left h.lo h.tp]
  have hR:0≤R:=le_trans (div_nonneg h.vp.le (sq_nonneg _)) hs
  have hv:V y≤R*(p+τ p)^2:=(div_le_iff₀ (sq_pos_of_pos hn)).mp hs |>.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hu _) hR)
  have ha:1<p*a y:=h.lower.trans (mul_lt_mul_of_pos_left h.outer h.power)
  have hc:1<p*b y*c y:=by nlinarith only [h.lower,mul_lt_mul_of_pos_left h.side (zero_lt_one.trans h.lower)]
  have hb:1<(p*b y)*(p*a y):=by nlinarith only [h.lower,mul_lt_mul_of_pos_left ha (zero_lt_one.trans h.lower)]
  have hm:0≤p+p^2:=add_nonneg h.power.le (sq_nonneg p)
  have hk:(p+p^2)*V y≤(p+p^2)*R*(p+τ p)^2:=by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hv hm
  have he:=mul_nonneg (sq_nonneg p) h.vp.le
  have hf:=mul_nonneg h.power.le h.vp.le
  unfold V at hk he hf
  constructor
  · linarith only [hk,mul_lt_mul_of_pos_left hc h.ap,he]
  linarith only [hk,mul_lt_mul_of_pos_left hb h.cp,hf]
theorem bounded (p C:ℝ) (x:Box):IsCompact (closure (reached p C x)):=by
  let v:=(p+p^2)*size p x*(p+τ p)^2
  have hm:reached p C x⊆Icc 0 v ×ˢ Icc 0 v ×ˢ Icc 0 v:=by
    intro y hy
    obtain ⟨h,ht,_⟩:=hy.1.target_mem
    obtain ⟨ha,hv⟩:=h.bounds ht.le hy.2.speed
    exact ⟨⟨h.ap.le,ha⟩,⟨h.gap.le,h.outer.le.trans ha⟩,⟨h.cp.le,hv⟩⟩
  exact ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).of_isClosed_subset
    isClosed_closure (closure_minimal hm (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)))
theorem enclose (hx:x∈area p C) (hy:y∈closure (reached p C x)):Base p y ∧ L p y<0 ∧ 1≤p*b y:=by
  have ha:a x≤a y:=holds hy continuousAt_const continuousAt_fst (fun _ h=>h.2.first)
  have hb:b y≤b x:=holds hy continuousAt_snd.fst continuousAt_const (fun _ h=>h.2.second)
  have hc:c x≤c y:=holds hy continuousAt_const continuousAt_snd.snd (fun _ h=>h.2.third)
  have hd:1≤p*b y:=holds hy continuousAt_const (continuousAt_const.mul continuousAt_snd.fst) (fun _ h=>h.1.target_mem.1.lower.le)
  have hm:Base p y:=⟨hx.1.power,pos_of_mul_pos_right (zero_lt_one.trans_le hd) hx.1.power.le,
    (hb.trans_lt hx.1.outer).trans_le ha,hx.1.side.trans_le hc⟩
  exact ⟨hm,(holds hy hm.cL.continuousAt continuousAt_const (fun _ h=>h.2.rate)).trans_lt hx.2.1,hd⟩
end Chambers.Skies.Median.Coast.Wave