import AscendValeRangeCore261
/-! A weak return jet as in AscendValeTotalCore261.  The angular
coefficient is allowed to vary and strength can equal five. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open FourCycles.Confinement (Signed ZeroTrace LyapOrder)
open FourCycles.Confinement.Hopf (Half localNest)
open FourCycles.Focus.General (mode D4 D6 D8 F4 F6 F8 order)
open RootsChart
variable {a : Patch → Plane} {H : Signed (field (model p)) (vertex p)} {B : Half H}

namespace Germ
open FlatSheet (divided)


theorem limited_mark (h:Mark p):
    ∀ᶠ v in 𝓝 (code p),depth v=0→Shelf.grade (form v)=0→5≤Focused.strength (form v)→Mark (form v):=by
  by_cases he:Shelf.grade p=0
  · filter_upwards [crest_near h ((grade_eq_zero h).mp he)] with v hv ha hb hc
    exact hv ⟨ha,hb.ge,hc⟩
  filter_upwards [(grade_cont h.toArea.toIndex).eventually_ne he] with v hv _ hb _ using (hv hb).elim

theorem limited_jets (h:Mark p) (ha:Pin p (vertex p) a) (H:Signed (field (model p)) (vertex p)):
    ∀ᶠ v in 𝓝 (code p),5≤Focused.strength (form v)→
      (∀ i<2,coeff i (fun r=>gap a H ((v,r),0))=0) ∧
      W (gap a H) (v,0)=Shelf.grade (form (cap v 0))*small (form (cap v 0)):=by
  have ht:=lift h
  have hv:=(input_reg h.toArea.toIndex ha).continuousAt.tendsto
  rw [input_base ha] at hv
  filter_upwards [(hv.comp ht).eventually (Hopf.jet_form H), ht.eventually (bud_near h ha),
    ht.eventually (limited_mark h)] with v he hh hj h₅
  let z:=cap v 0
  let r:=form z
  let w:=anchor r
  obtain ⟨hu,hv⟩ := hh (cap_depth v 0)
  have hw : input a z=w := Prod.ext rfl hv
  simp only [Function.comp_apply,show input a (cap v 0)=w from hw] at he
  have h₀ : vel w.1 w.2=0 := (evalu _ _).symm.trans hu.zero
  let Q := mode (field w.1) w.2
  have hc (i : ℕ) : coeff i (fun r => gap a H ((v,r),0))=Hopf.jet H w i := by
    rw [←hw];rfl
  rw [W_coeff,hc]
  by_cases hd : D4 Q=0
  · have hg := hu.base_jet hd

    have h₅':5≤Focused.strength r:=h₅
    have hk:=hj (cap_depth v 0) hg h₅'
    have hf:Hopf.first (model r) (vertex r)=0:=by change 8*D4 Q=0;rw [hd,mul_zero]
    have h₀' (i:ℕ) (hi:i≤2):Hopf.jet H w i=0:=by
      rcases h₅'.eq_or_lt with hu'|hu'
      · obtain ⟨hl,hm⟩:=hk.third hf hu'.symm
        rw [he _ _ _ (F8 Q hd hl) hm.ne' h₀ hu.trace' i (by omega),zero_pow (by omega),zero_mul]
      rw [he _ _ _ (F6 Q hd) (hk.second hf hu').ne h₀ hu.trace' i (by omega),zero_pow (by omega),zero_mul]
    exact ⟨fun i hi=>(hc i).trans (h₀' i (by omega)),by rw [h₀' 2 le_rfl,hg,zero_mul]⟩
  have hs := he _ _ _ (F4 Q) hd h₀ hu.trace'
  constructor
  · intro i hi
    rw [hc,hs i (by omega),zero_pow (by omega),zero_mul]
  have ht := hu.first
  rw [←hu.grade,Hopf.first] at ht
  rw [hs 2 (by decide)]
  change (0:ℝ)^0*(Hopf.pref (anchor r) 2*D4 (mode (field (model r)) (vertex r)))=Shelf.grade r*small r
  unfold small
  have hpos : 0<omega r := hu.freq_pos
  field_simp
  linear_combination (Hopf.pref (anchor r) 2)*ht

theorem limited_gap (h:Mark p) (ha:Pin p (vertex p) a) (H:Signed (field (model p)) (vertex p)):
    ∀ᶠ z:ℝ×Patch in 𝓝 (0,code p),0<z.1→depth z.2=0→5≤Focused.strength (form z.2)→
    δ (form z.2) (vertex (form z.2)) z.1=z.1^3*W (gap a H) (z.2,z.1):=by
  filter_upwards [physical h ha H,continuousAt_snd.eventually (bud_near h ha),
    continuousAt_snd.eventually (limited_jets h ha H)] with z hz hv hw hr hd h₅
  obtain ⟨r,u⟩:=z
  have h₀:F₀ (gap a H) (u,0)=0:=(hw h₅).1 0 (by decide)
  have h₁:cut (F₀ (gap a H)) (fun _=>0) (u,0)=0:=(hw h₅).1 1 (by decide)
  have he:=divided (F₀ (gap a H)) u r
  rw [divided (cut (F₀ (gap a H)) (fun _=>0)) u r,h₁,h₀] at he
  rw [←(hv hd).2,(hz hr).2,mark,hd]
  change r*F₀ (gap a H) (u,r)=r^3*W (gap a H) (u,r)
  rw [he];unfold W;ring
end Germ
end Chambers.Ascend.Basin.Vale