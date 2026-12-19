import SkiesEchoClear261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave.Echo
open Chambers.Affine Trine Wheel
open Jet.Patch (line line_zero holds)
variable {p C R:ℝ} {x y:Box}
theorem ct (p:ℝ):ContDiff ℝ 1 (t p):=by unfold t T a b c;fun_prop
theorem Force.cs (hx:Force p x):ContDiffAt ℝ 1 (size p) x:=by
  have he:=pow_ne_zero 4 hx.time.ne'
  have hv:ContDiff ℝ 1 V:=by unfold V a b c;fun_prop
  exact hv.contDiffAt.div ((ct p).contDiffAt.pow 4) he
theorem Force.near (hx:Force p x) (hl:0<L p x):∀ᶠ y in 𝓝 x,Force p y:=by
  filter_upwards [hx.toRange.near,hx.cL.continuousAt.eventually_const_lt hl] with y hy hv using ⟨hy,hx.heavy,hv.le⟩
def area (p C:ℝ):Set Box:={x|Force p x∧0<L p x∧Clear p C x}
structure Account (p:ℝ) (x y:Box):Prop where
  first:a x≤a y
  second:b y≤b x
  third:c x≤c y
  rate:L p x≤L p y
  time:t p x≤t p y
  speed:size p y≤size p x
def reached (p C:ℝ) (x:Box):Set Box:={y|JoinedIn (area p C) x y∧Account p x y}
theorem entered (h:x∈area p C):x∈reached p C x:=⟨JoinedIn.refl h,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩
theorem Force.bounds (h:Force p y) (ht:t p y≤1) (hs:size p y≤R):
    a y≤(p+p^2)*R ∧ c y≤(p+p^2)*R:=by
  have hv:V y≤R:=le_trans (le_div_self h.vp.le (pow_pos h.time 4) (pow_le_one₀ h.time.le ht)) hs
  have ha:1<p*a y:=h.lower.trans (mul_lt_mul_of_pos_left h.outer h.power)
  have hc:1<p*b y*c y:=by nlinarith only [h.lower,mul_lt_mul_of_pos_left h.side (zero_lt_one.trans h.lower)]
  have hb:1<(p*b y)*(p*a y):=by nlinarith only [h.lower,mul_lt_mul_of_pos_left ha (zero_lt_one.trans h.lower)]
  have hm:0≤p+p^2:=add_nonneg h.power.le (sq_nonneg p)
  have hk:(p+p^2)*V y≤(p+p^2)*R:= mul_le_mul_of_nonneg_left hv hm
  have he:=mul_nonneg (sq_nonneg p) h.vp.le
  have hf:=mul_nonneg h.power.le h.vp.le
  unfold V at hk he hf
  constructor
  · linarith only [hk,mul_lt_mul_of_pos_left hc h.ap,he]
  linarith only [hk,mul_lt_mul_of_pos_left hb h.cp,hf]
theorem bounded (hu:∀y∈reached p C x,t p y≤1):IsCompact (closure (reached p C x)):=by
  let v:=(p+p^2)*size p x
  have hm:reached p C x⊆Icc 0 v ×ˢ Icc 0 v ×ˢ Icc 0 v:=by
    intro y hy
    obtain ⟨h,ht,_⟩:=hy.1.target_mem
    obtain ⟨ha,hv⟩:=h.bounds (hu _ hy) hy.2.speed
    exact ⟨⟨h.ap.le,ha⟩,⟨h.gap.le,h.outer.le.trans ha⟩,⟨h.cp.le,hv⟩⟩
  exact ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).of_isClosed_subset
    isClosed_closure (closure_minimal hm (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)))
theorem enclose (hx:x∈area p C) (hy:y∈closure (reached p C x)):Force p y ∧ 0<L p y:=by
  have ha:a x≤a y:=holds hy continuousAt_const continuousAt_fst (fun _ h=>h.2.first)
  have hb:b y≤b x:=holds hy continuousAt_snd.fst continuousAt_const (fun _ h=>h.2.second)
  have hc:c x≤c y:=holds hy continuousAt_const continuousAt_snd.snd (fun _ h=>h.2.third)
  have hd:1≤p*b y:=holds hy continuousAt_const (continuousAt_const.mul continuousAt_snd.fst) (fun _ h=>h.1.target_mem.1.lower.le)
  have hm:Base p y:=⟨hx.1.power,pos_of_mul_pos_right (zero_lt_one.trans_le hd) hx.1.power.le,
    (hb.trans_lt hx.1.outer).trans_le ha,hx.1.side.trans_le hc⟩
  have ht:0<t p y:=hx.1.time.trans_le (holds hy continuousAt_const (ct p).continuous.continuousAt (fun _ h=>h.2.time))
  have hl:0<L p y:=hx.2.1.trans_le (holds hy continuousAt_const hm.cL.continuousAt (fun _ h=>h.2.rate))
  exact ⟨⟨⟨hm,ht,width hm ht hl.le⟩,hx.1.heavy,hl.le⟩,hl⟩
end Chambers.Skies.Median.Coast.Wave.Echo