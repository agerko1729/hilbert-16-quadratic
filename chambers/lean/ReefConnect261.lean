import ReefPark261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
open FourCycles.Confinement (Signed ZeroTrace HasRay LyapOrder)
variable {z:Space} {w:Site} {i:Kind}
namespace Lens
open RootsChart
variable {f g:Coeff}
theorem Label.spread (hf:Label f i z) (hz:z∈Domain i):∀ᶠ v in 𝓝 z,v∈Domain i → Label f i v:=by
  have hh:=eventually_eventually_nhds.mpr (hf.scope hz)
  filter_upwards [(centerC.tendsto z).eventually hh] with v hv hk
  exact mem_closure_iff_frequently.mpr (((abundance hk).and_eventually hv).mono fun _ h=>⟨h.1,h.2 h.1⟩)
theorem Label.everywhere (hf:Label f i z) (hz:z∈Domain i) {v:Space} (hk:v∈Domain i):Label f i v:=by
  let Y:=↥(Domain i)
  let : PreconnectedSpace Y:=Subtype.preconnectedSpace (Domain.convex i).isPreconnected
  let S:Set Y:={y | Label f i y.val}
  have hc:IsClosed S:=isClosed_closure.preimage (centerC.comp continuous_subtype_val)
  have ho:IsOpen S:=by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hp:Label f i x.val:=hx
    exact ((continuous_subtype_val.tendsto x).eventually (hp.spread x.property)).mono fun y hy=>hy y.property
  have he:S=univ:=IsClopen.eq_univ ⟨hc,ho⟩ ⟨⟨z,hz⟩,hf⟩
  exact show (⟨v,hk⟩:Y)∈S from he.symm ▸ mem_univ _
def Meets (f:Coeff) (i:Kind):=∃z∈Domain i,Label f i z
theorem Meets.all (hf:Meets f i) (hz:z∈Domain i):Label f i z:=hf.choose_spec.2.everywhere hf.choose_spec.1 hz
theorem Meets.join (hf:Meets f i) (hg:Meets g i):JoinedIn U f g:=by
  obtain ⟨z,hz,hg⟩:=hg
  exact (hf.all hz).unique hg hz
theorem Label.prepend (hf:Label f i z) (hj:JoinedIn U g f):Label g i z:=
  closure_mono (show {a | At f i a}⊆{a | At g i a} from fun _ ha=>⟨ha.1,hj.trans ha.2⟩) hf
theorem Meets.prepend (hf:Meets f i) (hj:JoinedIn U g f):Meets g i:=
  ⟨_,hf.choose_spec.1,hf.choose_spec.2.prepend hj⟩
end Lens
end Chambers.Rock.Reef