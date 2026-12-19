import AscendValeBroad261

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

open Shelf (grade)
variable {b : Bool} {f : Coeff} {d : Base} {a : Patch → Plane}

theorem dock_depth {z : Patch} (h : z∈dock f b) : depth z<0 := by
  obtain ⟨_,⟨_,ha,m,ht,⟨u⟩⟩,_⟩ := h
  exact below ha u ht

def Course (f : Coeff) (b : Bool) (p : Params) (d : Base) :=
  ∀ᶠ s in 𝓝[>] (0:ℝ),Gate f b (move p d s) ∧ side (move p d s) b

theorem launch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {P : Set (E × Patch)} (h : Mark p) (ha : Pin p (vertex p) a)
    (hc : (x,code p)∈closure P) (he : ∀ z∈P,z.2∈dock f b)
    (hd : Tangent p d) (hs : Seat p b d)
    (hp : ∀ᶠ z in 𝓝 ((x,code p),(0:ℝ)),z.1∈P → 0<z.2 →
      Breach (form (forward d z.1.2 z.2)) (a (forward d z.1.2 z.2))) : Course f b p d := by
  let w : (E × Patch) × ℝ → Patch := fun z => forward d z.1.2 z.2
  have ht : AnalyticAt ℝ (fun z : (E × Patch) × ℝ => (z.1.2,z.2)) ((x,code p),0) :=
    (analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd
  have hv : AnalyticAt ℝ w ((x,code p),0) := (forward_reg d (code p,0)).comp_of_eq ht rfl
  have h₀ : w ((x,code p),0)=code p := start d _
  have hu := nearby_win (b:=b) h ha
  rw [←h₀] at hu
  have hK := hs.maintains h.toArea hd
  have hm : ∀ᶠ z in 𝓝 ((x,code p),(0:ℝ)), z.1∈P → 0<z.2 →
      Win (form (w z)) ∧ side (form (w z)) b := by
    filter_upwards [hv.continuousAt.eventually hu,ht.continuousAt.eventually hK,hp] with z hz hk hg hs hr
    have h₁ := he z.1 hs
    have h₂ := hk hr (.inr h₁.2.2)
    exact ⟨hz (by simpa only [w,depth_same] using dock_depth h₁) h₂ (hg hs hr),h₂⟩
  have hj := sail h hc (A:=w) (by simpa only [w,start] using he) hv h₀
    (Eventually.of_forall fun _ => (depth_same ..).trans (depth_zero h)) hm
  have hh : ContinuousAt (fun t : ℝ => (code p,t)) 0 := by fun_prop
  filter_upwards [hj,(hh.eventually hK).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t hj hk ht
  exact ⟨hj,hk ht (.inl rfl)⟩

theorem available (h : Gate f b p) (hp : Breach p (vertex p))
    (hd : Tangent p d) (hs : Seat p b d) : Course f b p d := by
  obtain ⟨a,ha⟩ := pin h.toMark
  have he := hp.stay h.toMark.toArea.toIndex ha h.toMark.zero
  rw [←start d (code p)] at he
  apply launch (x:=(0:ℝ)) (P:=Set.univ ×ˢ dock f b) h.toMark ha
    (by rw [closure_prod_eq];exact ⟨subset_closure (mem_univ _),h.enters⟩) (fun _ hz => hz.2) hd hs
  have hv : ContinuousAt (fun z : (ℝ × Patch) × ℝ => (z.1.2,z.2)) ((0,code p),0) := by fun_prop
  filter_upwards [hv.eventually ((forward_reg d (code p,0)).continuousAt.eventually he)] with z hz _ _
  exact hz

theorem fell {G : ℝ→ℝ} {v : ℝ} (h : HasDerivAt G v 0) (hv : v<0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), G s<G 0 := by
  have hd : 0<deriv (fun t => G 0-G t) 0 := by rw [(h.const_sub _).deriv];exact neg_pos.mpr hv
  filter_upwards [after_rise (r:=0) (f:=fun t=>G 0-G t) (sub_self _) hd] with s hs using sub_pos.mp hs

theorem rose {G : ℝ→ℝ} {v : ℝ} (h : HasDerivAt G v 0) (hv : 0<v) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), G 0<G s := by
  filter_upwards [fell h.fun_neg (neg_neg_of_pos hv)] with s hs using neg_lt_neg_iff.mp hs

end Chambers.Ascend.Basin.Vale
