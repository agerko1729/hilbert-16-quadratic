import BautinPush261
import BautinNodes261
import BautinSeven261

/-! No periodic image surrounds a third-order weak mark. For
positive T, periodic images are excluded everywhere. -/
open Set
noncomputable section
namespace Chambers.Bautin
open Chambers.Affine
variable {a p : Plane} {f g : Coeff}

def Free (f : Coeff) (p : Plane) := ∀ G, (field f).PeriodicOrbit G → ¬FourCycles.Surrounds G p
def Blank (f : Coeff) := ∀ G, ¬(field f).PeriodicOrbit G

theorem Free.pull (e : FourCycles.Conjugacy (field f) (field g)) (hg : Free g (e.map p)) : Free f p :=
  fun _ h hs => hg _ (e.periodic h) (FourCycles.Conjugacy.surrounds_map _ hs)

theorem free_push {u : Plane} {M : Matrix2} (h : Pushes M u f g) :
    Free f 0 ↔ Free g u := by
  have he : h.conjugacy.map 0=u := by change act M 0 + u=u;rw [act_zero,zero_add]
  constructor
  · intro hf
    apply Free.pull h.conjugacy.symm
    have hv : h.conjugacy.symm.map u=0 := h.conjugacy.map.symm_apply_eq.mpr he.symm
    rwa [hv]
  intro hg
  apply Free.pull h.conjugacy
  rwa [he]

theorem free_scale {r : ℝ} (hr : r≠0) : Free f p ↔ Free (r • f) p :=
  ⟨Free.pull (clockChange f r hr).symm,Free.pull (clockChange f r hr)⟩

theorem Range.free {q c : ℝ} (h : Range q c) : Free (model (opposite q c)) (shift q c) := by
  intro G hG hs
  have he : field (model (opposite q c))=(opposite q c).field := rfl
  rw [he] at hG
  obtain ⟨x,_,_,hm⟩ := FourCycles.Confinement.launches hG hs
  obtain ⟨z,hz,hmo,⟨T,hT,hper⟩,rfl⟩ := hG
  obtain ⟨t,ht⟩ := hm true
  refine h.no_orbit ⟨z,hz,hmo,T,hT,hper⟩ ⟨t,?_⟩
  change 0<(z t).2
  rw [ht]
  simpa [shift,A,opposite] using h.hp.1

theorem canonical_free (ha : a ∈ BautinBands.canonical) : Free (F a) 0 := by
  obtain ⟨u,n,M,hm,hM⟩ := choice ha
  exact (free_push hM).mp ((free_scale hm.opp.nz).mpr ((free_push hm.push).mpr hm.opp.free))

theorem canonical_blank (ha : a ∈ BautinBands.canonical) (h : 0 < BautinBands.T a.1 a.2) :
    Blank (F a) := by
  intro Γ hΓ
  have hΓ' := hΓ
  obtain ⟨z,hz,hmo,⟨T,hT,hper⟩,rfl⟩ := hΓ'
  let L : FourCycles.Loop (field (F a)) := ⟨z,hz,hmo,T,hT,hper⟩
  obtain ⟨p,hp,hs⟩ := L.encloses
  rw [unique_focus h (FourCycles.enclosed_good hs hp)] at hs
  exact canonical_free ha _ hΓ hs

theorem free {z : Mark} (hz : z ∈ Weak) : Free z.1 z.2 := by
  obtain ⟨hd,he⟩ := data_chart hz
  rw [←he]
  generalize data z = y at hd ⊢
  rcases y with ⟨a,x,r,k,w,p⟩
  obtain ⟨ha,hx,_,hk,hw,_⟩ := hd
  change x ≠ 0 at hx
  change k < 0 at hk
  change 0 < w at hw
  exact (free_push (build_spec hk.ne)).mp ((free_push (normal_push a hx hw.ne')).mpr
    ((free_scale hw.ne').mp (canonical_free ha)))

theorem blank {z : Mark} (hz : z ∈ Weak)
    (h : 0 < BautinBands.T (data z).1.1 (data z).1.2) : Blank z.1 := by
  obtain ⟨hd,he⟩ := data_chart hz
  rw [←he]
  generalize data z = y at h hd ⊢
  rcases y with ⟨a,x,r,k,w,p⟩
  obtain ⟨ha,hx,_,hk,hw,_⟩ := hd
  change x ≠ 0 at hx
  change k < 0 at hk
  change 0 < w at hw
  have hs := build_spec (p:=p) (r:=r) (w:=w) (C:=mode a x) hk.ne
  have hm := normal_push a hx hw.ne'
  intro G hg
  exact canonical_blank ha h _ ((clockChange _ _ hw.ne').symm.periodic
    (hm.conjugacy.periodic (hs.conjugacy.symm.periodic hg)))

end Chambers.Bautin
