import HoldApex261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Wheel Chambers.Affine
variable {P E:Base} {K S:Set Plane} {V:Plane→Plane}
def rush (P:Base) (x:Plane):= 0<spin P.W x ∨ x.2<0 ∧ 0<SecWeak.D P.a P.b (-P.h) x
theorem rush_go {L:Deform} (h:∀x∈L.disk K,x≠0 → rush P x) : L.pushes P.W K := by
  intro x hx hn d he
  rcases h _ hx hn with hk|⟨hy,hu⟩
  · rw [spin,he,wedge_scale₂,wedge_fixed,mul_zero] at hk
    exact (lt_irrefl _ hk).elim
  exact rising_at hu hy he
def shelter (P:Base):= ¬badInfinity P.W → SimpleZeros P.W → Hold.Pressed (reverse P.W)
theorem Armored.shelter {L:Deform} {t:ℝ} {Q:Base} (h:Armored P L Q.W t K)
    (hg:Guard P.W K) (hL:Sectorial P) (ht:0<t) (hp:∀x∈L.disk K,x≠0 → rush Q x):shelter Q:=by
  intro hi hs
  exact Hold.press hg (SecWeak.rotor ..) hs hi (Rich.seen Q).det
    ((h.near hg).mono fun _ hk=>hk.exits hg hL ht) (rush_go hp)
theorem Cover.next (h : Cover V S) (hg : Guard P.W K) (hL : Sectorial P) (hd : 0<P.d)
    (hv : vertical P (V (1,0))) (hE : ∀ p∈rim K,checked P E V p) :
    ∀ᶠ q : Base×ℝ in 𝓝 (E,0),0<q.2 → shelter (P+q.2 • q.1) := by
  have hx := (h.armored hg hE).and (h.rich_up (E:=E) hg hL hd hv)
  have ht:Tendsto (fun q:Base×ℝ=>(q,(0:ℝ))) (𝓝 (E,0)) (𝓝 (stage E)):=tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually hx] with q hq ht
  have he:=hq.1 ht
  have hm:fnew P (q,0)=(P+q.2 • q.1).W:=by
    ext i;fin_cases i <;>simp [fnew,fresh,bias]
  rw [hm] at he
  exact he.shelter hg hL ht (hq.2 ht)
theorem outward.next (h : outward P E V K) (hg : Guard P.W K) (hL : Sectorial P) (hd : 0<P.d) :
    ∀ᶠ q : Base×ℝ in 𝓝 (E,0),0<q.2 → shelter (P+q.2 • q.1) := by
  let T:=insert ((1,0):Plane) (rim K)
  have hT : IsCompact T := hg.compact_rim.insert _
  have hQ : 0∉T := by
    rintro (he|he)
    · simpa using congrArg Prod.fst he
    exact hg.nonzero he.1 rfl
  have hc : ∀ x∈T, ContDiffAt ℝ 1 V x := by
    rintro x (rfl|hx)
    · exact h.2.1
    exact (h.2.2 x hx).1
  obtain ⟨U,S,hu,he⟩:=Cover.localize hT hQ hc
  have hv:=he (1,0) (mem_insert ..)
  apply hu.next hg hL hd (hv.self_of_nhds.symm ▸ h.1)
  intro x hx
  have hv:=he x (mem_insert_of_mem _ hx)
  obtain ⟨h₁,h₂⟩:=h.2.2 x hx
  refine ⟨h₁.congr_of_eventuallyEq hv,?_⟩
  rw [stage_reaction,hv.self_of_nhds,hv.fderiv_eq,←stage_reaction];exact h₂

end Chambers.Sct.Cut
namespace Chambers.Sct.Hold
open Cut Wheel
variable {P:Base} {r l:ℝ} {B:Plane}
theorem guarded_step (h:Rich.Box P r) (hp:Pass P B l) (he:¬FreeWall P):
    ∀ᶠ q:Base×ℝ in 𝓝 (E B,0),0<q.2 → shelter (P+q.2 • q.1) ∧ ¬FreeWall (P+q.2 • q.1):=by
  have hx:∃ K,Guard P.W K := by
    by_contra! hh
    exact he ⟨h.clean hh,h.merit⟩
  obtain ⟨K,hK⟩:=hx
  obtain ⟨V,hV⟩:=out h.localRim hp hK
  filter_upwards [hV.next hK h.localRim h.time,hV.cutsBack hK h.localRim h.time] with q hh he ht
  exact ⟨hh ht,he ht⟩
end Chambers.Sct.Hold