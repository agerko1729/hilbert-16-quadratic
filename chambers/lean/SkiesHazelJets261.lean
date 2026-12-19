import SkiesHazelPhase261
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


theorem open_jets (h:Mark p) (ha:Pin p (vertex p) a) (H:Signed (field (model p)) (vertex p)):
    ∀ᶠ v in 𝓝 (code p),
      (∀ i<2,coeff i (fun r=>gap a H ((v,r),0))=0) ∧
      W (gap a H) (v,0)=Shelf.grade (form (cap v 0))*small (form (cap v 0)):=by
  have ht:=lift h
  have hv:=(input_reg h.toArea.toIndex ha).continuousAt.tendsto
  rw [input_base ha] at hv
  have hν:Continuous (fun z:Patch=>Focused.strength (form z)):=by unfold Focused.strength form;dsimp;fun_prop
  have hl:4<Focused.strength p:=lt_of_lt_of_le (by norm_num) h.strength
  have hp:=((params_cont (v:=code p) h.toArea.toIndex h.toArea.pos).2.1).eventually_const_lt (h.theta.trans h.back)
  filter_upwards [(hv.comp ht).eventually (Hopf.jet_form H), ht.eventually (bud_near h ha),
    limited_jets h ha H, ht.eventually hp, ht.eventually (hν.continuousAt.eventually_const_lt hl)] with v he hh hj hp hl
  by_cases h₅:5≤Focused.strength (form v)
  · exact hj h₅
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

    have h₅':Focused.strength r<5:=lt_of_not_ge h₅
    have hf:Hopf.first (model r) (vertex r)=0:=by change 8*D4 Q=0;rw [hd,mul_zero]
    have h₀' (i:ℕ) (hi:i≤2):Hopf.jet H w i=0:=by
      rw [he _ _ _ (F6 Q hd) (hu.lower_second hf hp hl h₅').ne' h₀ hu.trace' i (by omega),zero_pow (by omega),zero_mul]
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

end Germ
end Chambers.Ascend.Basin.Vale