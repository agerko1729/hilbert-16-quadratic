import LagoonDeck261
import LagoonStill261

/-! What the maximal slope sees to its right. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a:Sheet}
theorem aimed.near (h:a.aimed f):∀ᶠ b in 𝓝 a,b.aimed f:=
  ((cont.comp (continuous_id.prodMk continuous_const)).tendsto _).eventually (Hopf.approaches.near h)
theorem aimed.limit (h:a.clear) (hf:∃ᶠ b in 𝓝 a,b.aimed f):a.aimed f:=by
  obtain ⟨g,hg⟩:=h.ready.exists (a.mark _).1 (a.mark _).2.1
  obtain ⟨_,h₁,h₂⟩:=(hf.and_eventually (aimed.near hg)).exists
  exact hg.prepend (h₁.join h₂)
end Sheet
namespace Lagoon.Sec
variable {c:Sec}
theorem Live.inward (h:c.Live) (hp:0<c.P):c.α*c.z'<0:=by
  have he:c.α*c.z'= -c.r/(c.P*c.ω):=by
    unfold α z' m;field_simp [h.1.ne',h.2.2.ne',sub_ne_zero.mpr h.2.1.symm]
  rw [he];exact div_neg_of_neg_of_pos (neg_neg_of_pos h.1) (mul_pos hp h.2.2)
theorem Live.fatter (h:c.Live) (hp:0<c.P) (ht:t<0):c.α^2<(c.Z t)^2:=by
  unfold Z;linarith only [mul_pos_of_neg_of_neg ht (h.inward hp),sq_nonneg (t*c.z')]
theorem Live.later (h:c.Live) (hp:0<c.P) {e:Sec} (he:e.α^2≤c.α^2):0≤c.time e:=by
  by_contra! hk
  exact (h.tz hp.ne' e ▸ h.fatter hp hk).not_ge he
def wake (c:Sec) (t:ℝ):=Cut.FreeWall (c.arc t) ∧ 1<c.sumAt t+c.prodAt t ∧ 0<c.gapAt t
theorem incoming {P:ℝ→Prop} (hh:∃ᶠ t in 𝓝 (0:ℝ),0≤t ∧ P t):P 0 ∨ ∃ᶠ t in 𝓝[>] (0:ℝ),P t:=by
  by_cases he:P 0
  · exact .inl he
  right;intro hk
  obtain ⟨t,⟨ht,hp⟩,hn⟩:=(hh.and_eventually (eventually_nhdsWithin_iff.mp hk)).exists
  exact hn (ht.lt_of_ne (by rintro rfl;exact he hp)) hp
theorem Roots.channel {i w:ℝ} (h:c.Roots i w) (he:c.Live) (hq:0<c.q) (hw:1<w) (hrw:c.r≤w)
    (hd:0≤c.d) (hk:∃ᶠ t in 𝓝 (0:ℝ),0≤t ∧ c.wake t):i≠0 ∧ i≠w:=by
  rcases incoming hk with hh|hh
  · have hp:0<c.P:=by unfold P;linarith only [hq]
    obtain ⟨hu,hv⟩:=Roots.take he hp.ne' h he c.self c.z0 hq.ne'
    have hj:=hh.2
    rw [gapAt,hu,hv] at hj
    constructor <;>intro e <;>rw [e] at hj
    · linarith only [hj.1]
    linarith only [hj.2]
  constructor
  · intro e;rw [e] at h
    obtain ⟨_,hu,hv⟩:=(hh.and_eventually (h.floor he hq hw hrw)).exists
    exact hu.2.1.not_gt hv
  intro e;rw [e] at h
  obtain ⟨_,hu,hv⟩:=(hh.and_eventually (h.ceiling he hq hw hd)).exists
  exact hu.2.2.not_gt hv
end Lagoon.Sec
namespace Lagoon.Tank
variable {X Y:Tank} {b:Bool} {c:Sec}
theorem Sail.bright (h:X.Sail b c) (hn:X.ell c<0) (hw:∃ᶠ t in 𝓝 (0:ℝ),0≤t ∧ (X.arm b).wake t):X.sheet.clear:=by
  let e:=X.arm b
  have hp:e.P≠0:=h.site.good.leading.ne'
  apply h.site.free.mp
  rcases Sec.incoming hw with he|he
  · exact e.arc0 hp ▸ he.1
  have ht:=h.site.sectorial
  have hpass:=h.live.pass hp (h.site.strong h.knot)
  have hh:=Cut.outward.leanPast (fun _ hg=>Hold.out ht hpass hg) ht (e.arc0 hp) (h.live.derivative hp) (he.mono fun _ h=>h.1)
  exact ⟨h.site.harbor.clean (SecWeak.origin ..).2.1 hh,(h.toLock.ell h.lead.ne').trans_lt hn⟩
theorem Lock.wake (h:X.Lock b c) (hv:(X.arm b).Live) (hh:∃ᶠ Y in 𝓝 X,Y.Stern b c f)
    (hp:∀Y:Tank,Y.Stern b c f → Y.z^2≤X.z^2):∃ᶠ t in 𝓝 (0:ℝ),0≤t ∧ (X.arm b).wake t:=by
  let e:=X.arm b
  have hm:Tendsto (fun Y:Tank=>e.time (Y.arm b)) (𝓝 X) (𝓝 0):=by
    have he:ContinuousAt (fun Y:Tank=>e.time (Y.arm b)) X:=(hv.ct e).comp_of_eq ((carm b).continuousAt (x:=X)) rfl
    simpa only [show e.time (X.arm b)=0 from e.time0] using he.tendsto
  apply hm.frequently
  refine hh.mono ?_
  intro Y hy
  have hu:=hy.toSail
  have he:e.Fiber (Y.arm b):=h.fiber.reverse.trans hu.fiber
  have hq:e.q≠0:=he.1.symm.trans_ne hu.site.good.1.1.ne'
  have hk:0<e.P:=h.P.symm ▸ hu.lead
  have hz:=hv.tz hk.ne' (Y.arm b)
  have ha: (Y.arm b).α^2≤(X.arm b).α^2:=by rw [hu.z,h.z];exact hp Y hy
  refine ⟨hv.later hk ha,?_,?_⟩
  · rw [(he.agree hk.ne' hz).1];exact hu.site.free.mpr hy.clear
  obtain ⟨hj,hl⟩:=Sec.Roots.take hv hk.ne' hu.site.roots hu.live he hz hq
  rw [Sec.gapAt,hj,hl]
  constructor
  · linarith only [mul_pos hu.site.rates.2.1 (one_pos.trans hu.site.hw)]
  linarith only [sq_pos_of_pos (sub_pos.mpr hu.site.rates.2.2.2.1)]
end Lagoon.Tank
end Chambers.Sct.Inlet
